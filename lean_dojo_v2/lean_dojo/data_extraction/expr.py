"""Helpers for the structured Lean ``Expr`` JSON emitted by ``ExtractData.lean``."""

from enum import StrEnum
from types import MappingProxyType
from typing import Any, Final, Mapping


class ExprKind(StrEnum):
    """Lean expression constructors represented in structured proof states."""

    BVAR = "bvar"
    FVAR = "fvar"
    MVAR = "mvar"
    SORT = "sort"
    CONST = "const"
    APP = "app"
    LAM = "lam"
    FORALL = "forallE"
    LET = "letE"
    LIT = "lit"
    MDATA = "mdata"
    PROJ = "proj"

    @property
    def attr_names(self) -> tuple[str, ...]:
        return EXPR_KIND_TO_ATTR_NAMES[self.value]


EXPR_KIND_TO_ATTR_NAMES: Final[Mapping[str, tuple[str, ...]]] = MappingProxyType(
    {
        ExprKind.BVAR.value: ("index",),
        ExprKind.FVAR.value: ("fvarId",),
        ExprKind.MVAR.value: ("mvarId",),
        ExprKind.SORT.value: ("level",),
        ExprKind.CONST.value: ("name", "levels"),
        ExprKind.APP.value: ("fn", "arg"),
        ExprKind.LAM.value: ("name", "type", "body", "bi"),
        ExprKind.FORALL.value: ("name", "type", "body", "bi"),
        ExprKind.LET.value: ("name", "type", "value", "body", "nondep"),
        ExprKind.LIT.value: ("literalKind", "value"),
        ExprKind.MDATA.value: ("expr",),
        ExprKind.PROJ.value: ("typeName", "idx", "struct"),
    }
)


def attr_names_for_expr_kind(kind: str | ExprKind) -> tuple[str, ...]:
    """Return the JSON attribute names for a Lean ``Expr`` kind."""

    try:
        return ExprKind(kind).attr_names
    except ValueError as exc:
        expected = ", ".join(EXPR_KIND_TO_ATTR_NAMES)
        raise KeyError(
            f"Unknown Lean Expr kind {kind!r}. Expected one of: {expected}"
        ) from exc


def attr_names_for_expr(expr: Mapping[str, Any]) -> tuple[str, ...]:
    """Return the JSON attribute names for a structured Lean ``Expr`` object."""

    try:
        kind = expr["kind"]
    except KeyError as exc:
        raise KeyError("Structured Lean Expr JSON is missing a 'kind' field") from exc

    if not isinstance(kind, str):
        raise TypeError(f"Structured Lean Expr kind must be a string, got {kind!r}")

    return attr_names_for_expr_kind(kind)


def expr_attrs(expr: Mapping[str, Any]) -> dict[str, Any]:
    """Return the kind-specific attributes from a structured Lean ``Expr`` object."""

    return {name: expr[name] for name in attr_names_for_expr(expr)}
