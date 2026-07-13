import importlib.util
from pathlib import Path

import pytest


def _load_expr_module():
    expr_path = Path(__file__).parents[1] / "lean_dojo" / "data_extraction" / "expr.py"
    spec = importlib.util.spec_from_file_location("expr_test_module", expr_path)
    module = importlib.util.module_from_spec(spec)
    assert spec is not None and spec.loader is not None
    spec.loader.exec_module(module)
    return module


def test_expr_kind_attr_names_match_extract_data_schema():
    expr = _load_expr_module()

    assert dict(expr.EXPR_KIND_TO_ATTR_NAMES) == {
        "bvar": ("index",),
        "fvar": ("fvarId",),
        "mvar": ("mvarId",),
        "sort": ("level",),
        "const": ("name", "levels"),
        "app": ("fn", "arg"),
        "lam": ("name", "type", "body", "bi"),
        "forallE": ("name", "type", "body", "bi"),
        "letE": ("name", "type", "value", "body", "nondep"),
        "lit": ("literalKind", "value"),
        "mdata": ("expr",),
        "proj": ("typeName", "idx", "struct"),
    }
    assert expr.ExprKind.FORALL.attr_names == ("name", "type", "body", "bi")


def test_expr_helpers_return_kind_specific_attributes():
    expr = _load_expr_module()
    const_expr = {"kind": "const", "name": "Nat", "levels": ["0"]}

    assert expr.attr_names_for_expr_kind("app") == ("fn", "arg")
    assert expr.attr_names_for_expr(const_expr) == ("name", "levels")
    assert expr.expr_attrs(const_expr) == {"name": "Nat", "levels": ["0"]}


def test_expr_helpers_reject_invalid_expr_json():
    expr = _load_expr_module()

    with pytest.raises(KeyError, match="Unknown Lean Expr kind"):
        expr.attr_names_for_expr_kind("unknown")
    with pytest.raises(KeyError, match="missing a 'kind' field"):
        expr.attr_names_for_expr({})
    with pytest.raises(TypeError, match="must be a string"):
        expr.attr_names_for_expr({"kind": 1})
