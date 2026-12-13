"""Unambiguous numeric inputs and the exact similarity to the shape domain."""

import ast
import re
from fractions import Fraction
from itertools import combinations
from typing import NamedTuple

from ..solver import Q, add, cross, dot, mul, rational, sub, triangle

NUMBER = re.compile(r"(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]+))?")


def _number(token):
    match = NUMBER.fullmatch(token)
    if not match or abs(int(match[1] or 0)) > 100:
        raise ValueError("Use decimals or fractions with a decimal exponent from −100 to 100.")
    return Fraction(token)


def expression(source):
    """Return a rational or a closed arithmetic tree. Never evaluate user code."""
    if isinstance(source, bool) or not isinstance(source, (str, float, int)):
        raise ValueError("Each coordinate must be a number or a string.")  # noqa: TRY004 - invalid JSON field
    source = str(source).strip()
    if not source or len(source) > 160 or not source.isascii():
        raise ValueError("Enter a coordinate using at most 160 ASCII characters.")
    try:
        tree = ast.parse(source, mode="eval")
    except (SyntaxError, RecursionError) as exc:
        raise ValueError("Check coordinate syntax, e.g. 4.2, 7/3 or sqrt(3)/2.") from exc
    if sum(1 for _ in ast.walk(tree)) > 64:
        raise ValueError("Coordinate expression is too complex.")

    def parse(node):
        if isinstance(node, ast.Constant):
            return _number(ast.get_source_segment(source, node))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
            val = parse(node.operand)
            if isinstance(node.op, ast.UAdd):
                return val
            return -val if isinstance(val, Fraction) else ["neg", val]
        if isinstance(node, ast.BinOp):
            names = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.Div: "div"}
            kind = names.get(type(node.op))
            if not kind:
                raise ValueError("Only +, -, * and / are supported operators.")
            a, b = parse(node.left), parse(node.right)
            if kind == "div" and b == 0:
                raise ValueError("A coordinate has a zero denominator.")
            if isinstance(a, Fraction) and isinstance(b, Fraction):
                if kind == "add":
                    return a + b
                if kind == "sub":
                    return a - b
                if kind == "mul":
                    return a * b
                return a / b
            return [kind, a, b]
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
            args = [parse(arg) for arg in node.args]
            if node.func.id == "sqrt" and len(args) == 1:
                return ["sqrt", *args]
            if node.func.id == "root" and len(args) >= 3:
                if (
                    all(isinstance(x, Fraction) and x.denominator == 1 for x in args)
                    and 1 <= args[0] <= len(args) - 2
                    and args[-1] != 0
                ):
                    return ["root", *args]
                raise ValueError("Use root(k,c0,...,cn) with integer coefficients and k ≥ 1.")
        raise ValueError("Use numbers, arithmetic, sqrt(x) or root(k,c0,...,cn).")

    value = parse(tree.body)
    if isinstance(value, Fraction) and max(abs(value.numerator), value.denominator) >= 10**250:
        raise ValueError("Coordinate exceeds the supported size.")
    return value


def encode(value):
    """WL receives signed integers as text and explicit operations, never source."""
    if isinstance(value, Fraction):
        return ["rat", str(value.numerator), str(value.denominator)]
    return [value[0], *map(encode, value[1:])]


def read_vertices(points):
    if (
        not isinstance(points, (list, tuple))
        or len(points) != 3
        or any(not isinstance(p, (list, tuple)) or len(p) != 2 for p in points)
    ):
        raise ValueError("Enter exactly three vertices with two coordinates each.")
    parsed = [[expression(x) for x in p] for p in points]
    if any(isinstance(x, list) for p in parsed for x in p):
        return None, [[encode(x) for x in p] for p in parsed]
    return tuple(tuple(map(rational, p)) for p in parsed), None


class Frame(NamedTuple):
    vertices: tuple
    order: tuple
    base: tuple
    vertical: tuple
    scale2: Q
    tri: tuple

    def world(self, p):
        offset = add(mul(p[0], self.base), mul(p[1], self.vertical))
        return add(self.vertices[self.order[0]], offset)


def normalize(points):
    """Canonical order may reverse orientation. No square roots or rounded lengths."""

    def length2(i, j):
        d = sub(points[j], points[i])
        return dot(d, d)

    i, j = max(combinations(range(3), 2), key=lambda ij: length2(*ij))
    k = 3 - i - j
    if length2(i, k) > length2(j, k):
        i, j = j, i
    base = sub(points[j], points[i])
    delta = sub(points[k], points[i])
    area = cross(base, delta)
    if not area:
        raise ValueError(
            "Zero area. Move a vertex off the line and keep all three vertices distinct."
        )
    scale2 = dot(base, base)
    t, h = dot(base, delta) / scale2, abs(area) / scale2
    vertical = mul(1 if area > 0 else -1, (-base[1], base[0]))
    return Frame(points, (i, j, k), base, vertical, scale2, triangle(t, h))
