import importlib.util
import sys
import types
from dataclasses import dataclass
from pathlib import Path
from typing import Union, get_args, get_origin

from lxml import etree


@dataclass(eq=True, unsafe_hash=True)
class Pos:
    line_nb: int
    column_nb: int

    @classmethod
    def from_str(cls, s: str) -> "Pos":
        line, column = s[1:-1].split(",")
        return cls(int(line), int(column))

    def __iter__(self):
        yield self.line_nb
        yield self.column_nb

    def __repr__(self):
        return repr(tuple(self))


def _load_ast_module(monkeypatch):
    common = types.ModuleType("lean_dojo_v2.utils.common")
    common.camel_case = lambda s: s
    common.parse_int_list = lambda s: [int(x) for x in s.split(",") if x]
    common.parse_str_list = lambda s: [x for x in s.split(",") if x]

    def is_optional_type(tp):
        return get_origin(tp) is Union and type(None) in get_args(tp)

    def remove_optional_type(tp):
        return next(arg for arg in get_args(tp) if arg is not type(None))

    common.is_optional_type = is_optional_type
    common.remove_optional_type = remove_optional_type

    utils = types.ModuleType("lean_dojo_v2.utils")
    lean = types.ModuleType("ast_xml_test_pkg.lean")
    lean.LeanFile = object
    lean.Pos = Pos

    pkg = types.ModuleType("ast_xml_test_pkg")
    pkg.__path__ = []

    monkeypatch.setitem(sys.modules, "lean_dojo_v2.utils", utils)
    monkeypatch.setitem(sys.modules, "lean_dojo_v2.utils.common", common)
    monkeypatch.setitem(sys.modules, "ast_xml_test_pkg", pkg)
    monkeypatch.setitem(sys.modules, "ast_xml_test_pkg.lean", lean)

    ast_path = (
        Path(__file__).parents[1]
        / "lean_dojo"
        / "data_extraction"
        / "ast.py"
    )
    spec = importlib.util.spec_from_file_location("ast_xml_test_pkg.ast", ast_path)
    module = importlib.util.module_from_spec(spec)
    assert spec is not None and spec.loader is not None
    monkeypatch.setitem(sys.modules, "ast_xml_test_pkg.ast", module)
    spec.loader.exec_module(module)
    return module


def test_structured_state_fields_round_trip_as_json(monkeypatch):
    ast = _load_ast_module(monkeypatch)
    structured_after = [
        {
            "index": "goal_1",
            "lctx": [
                {
                    "index": 0,
                    "fvarId": "x",
                    "userName": "x",
                    "type": "Nat",
                    "kind": "default",
                    "bi": "default",
                    "value": None,
                    "nondep": None,
                }
            ],
            "target": {
                "kind": "const",
                "pretty": "Nat",
                "data": {"kind": "const", "name": "Nat", "levels": []},
            },
        }
    ]
    node = ast.OtherNode(
        None,
        Pos(1, 1),
        Pos(1, 8),
        [],
        kind="Lean.Parser.Tactic.fake",
        state_before="x : Nat\n⊢ Nat",
        state_after="no goals",
        structured_state_before=[],
        structured_state_after=structured_after,
        tactic="exact x",
    )

    parent = etree.Element("Root")
    node.to_xml(parent)

    xml_node = parent[0]
    assert xml_node.attrib["structured_state_before"] == "[]"

    loaded = ast.Node.from_xml(xml_node, None)
    assert isinstance(loaded.structured_state_before, list)
    assert loaded.structured_state_before == []
    assert isinstance(loaded.structured_state_after, list)
    assert loaded.structured_state_after == structured_after
