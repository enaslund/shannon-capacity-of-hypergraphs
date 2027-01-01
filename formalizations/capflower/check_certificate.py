"""Recompute the tangent inequality in Certificate.md using only rational numbers.

Run with Python 3.9 or later. The inputs are the literal tables in the Lean files.
The formal proof does not call this script.
"""

import re
from dataclasses import dataclass, field
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path

SOURCE = Path(__file__).resolve().parent / "Capflower"


@dataclass
class Term:
    """A value and its partial derivatives with respect to the log coordinates."""

    value: Q
    grad: dict = field(default_factory=dict)

    def __add__(self, other):
        if not isinstance(other, Term):
            return Term(self.value + other, self.grad)
        indices = self.grad.keys() | other.grad.keys()
        grad = {i: self.grad.get(i, 0) + other.grad.get(i, 0) for i in indices}
        return Term(self.value + other.value, grad)

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Term):
            return Term(self.value * other, {i: d * other for i, d in self.grad.items()})
        indices = self.grad.keys() | other.grad.keys()
        grad = {
            i: self.grad.get(i, 0) * other.value + self.value * other.grad.get(i, 0)
            for i in indices
        }
        return Term(self.value * other.value, grad)

    __rmul__ = __mul__

    def __rtruediv__(self, n):
        return Term(n / self.value, {i: -n * d / self.value**2 for i, d in self.grad.items()})

    def __truediv__(self, other):
        return self * (Q(1) / other)


def numbers(text):
    return [int(n) for n in re.findall(r"[0-9]+", text)]


params = (SOURCE / "Parameters.lean").read_text(encoding="utf-8")
p, q, ref = map(numbers, re.findall(r"\[([0-9,\s]+)\]", params))
assert (len(p), len(q), len(ref)) == (20, 12, 84)
assert all(10 <= f <= 980 for f in p + q)
assert all(10**7 <= c <= 3 * 10**9 for c in ref if c)

# The derivative of z_i with respect to log z_i is z_i.
z = [Term(Q(c, 10**9), {i: Q(c, 10**9)}) for i, c in enumerate(ref)]
g, width = z[3], z[5]  # width = 1 / lambda
x, y, a, b = [z[i::4] for i in range(6, 10)]
d = (2866 + 1 / g) / 4613


def L(i, u, v):
    return (p[i] * u / x[i] + (1000 - p[i]) * v / y[i]) / 1000


def T(i, u, v):
    return ((1000 - q[i]) * u / a[i] + q[i] * v / b[i]) / 1000


def line(i, u, v):
    if i == 0:
        return u
    if i == 1:
        return v + u / width
    return L(i - 2, u, v)


def quad(i, j, k, l, middle, outer, last):
    """Check the two sets in each ternary section, then apply the supporting lines."""
    sets = [[5, 7, 10, 15, 16, 20, 21, 23], [13, 17, 25, 14, 22, 26]]
    sections = []
    for s, signs in enumerate([(1, 1, -1), (1, -1, 1), (-1, 1, -1)]):
        group = {}
        totals = [0, 0]
        for label, indices in enumerate(sets):
            for n in indices:
                xyz = tuple(sign * (n // 3**r) % 3 for r, sign in enumerate(signs))
                word = xyz + ((s - sum(xyz)) % 3,)
                assert word not in group
                group[word] = label
                totals[label] += prod((a if v else b)[h] for v, h in zip(word, (i, j, k, l)))
        for triple in combinations(group, 3):
            if all(sum(col) % 3 == 0 for col in zip(*triple)):
                assert sum(group[w] for w in triple) == 1
        sections.append(L(middle if s == 0 else outer, *totals))
    assert sections[1] == sections[2]
    return T(last, sections[1], sections[0])


def instructions(text):
    for item in text.split(","):
        name, *args = item.split()
        yield name, list(map(int, args))


def parity(program):
    """Each entry stores the set of sites used and the resulting odd or even term."""
    factors, steps = map(instructions, re.findall(r"\[([^\]]+)\]", program))
    weights, discounts, ternary = [], [], []
    for name, args in factors:
        if name == ".unit":
            assert not args
            weight, discount = Term(Q(2)), 1 / g
        else:
            (i,) = args
            assert name in (".trit", ".bit")
            if name == ".trit":
                weight, discount = 2 * a[i] / b[i], b[i]
            else:
                weight, discount = x[i] / y[i], y[i]
        weights.append(weight)
        discounts.append(discount)
        ternary.append(name != ".bit")

    history = []

    def extend(r, i, k, odd):
        (first, o), (second, e) = history[-r - 1]
        assert first == second and i not in first
        w = weights[i]
        if odd:
            price = line(k, w * e, o + w)
        elif ternary[i]:
            price = T(k, w * o / 2, e)
        else:
            price = line(k, w * o, e)
        return first | {i}, price

    for name, args in steps:
        if name == ".pair":
            i, j = args
            assert i != j
            odd = {i, j}, weights[i] + weights[j]
            even = {i, j}, weights[i] * weights[j]
        else:
            odd = extend(*args[:3], odd=True)
            if name == ".triangle":
                i, j, k, h = args[3:]
                assert len({i, j, k}) == 3
                u, v, w = weights[i], weights[j], weights[k]
                even = {i, j, k}, T(h, u * (v + w) / 2, v * w)
            else:
                assert name == ".step"
                even = extend(*args[3:], odd=False)
        history.append((odd, even))
    (first, o), (second, e) = history[-1]
    assert first == second == set(range(len(weights)))
    print(f"Parity on {len(weights)} sites used {len(history)} instructions")
    return (width + o + e) * prod(discounts) / 2


def row(name, text):
    if name == "parity":
        return parity(text)
    args = list(map(int, text.split()))
    return {
        "loY": lambda i: Q(1000 - p[i], 1000) / y[i],
        "slope": lambda i: y[i] + x[i] / width,
        "contact": lambda i, j: L(j, x[i], y[i]),
        "uniform": lambda j: T(j, 1 / g, 1 / g),
        "trit": lambda i, j: T(j, a[i], b[i]),
        "cube": lambda i: L(i, 2 * d * d, g * d * d * d),
        "quad": quad,
    }[name](*args)


def check():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    source = (SOURCE / "Certificate.lean").read_text(encoding="utf-8")
    table = source.split("def rows")[1].split(":=")[1].split("theorem")[0]
    rows = re.findall(r"\(([0-9]+),\s*\.(\w+)([^()]*)\)", table)
    assert len(rows) == table.count("(") == table.count(")") == 48
    constant = Q(0)
    h = [Q(0)] * len(z)
    for weight, name, args in rows:
        m, f = int(weight), row(name, args)
        assert m > 0 and f.value > 0 and isinstance(f.value, Q)
        constant += m * (1 - 1 / f.value)
        for i, derivative in f.grad.items():
            assert ref[i] > 0 and isinstance(derivative, Q)
            h[i] += m * derivative / f.value
    residual = sum(map(abs, h))
    assert constant > Q("5507.35") and residual < Q("43.455")
    margin = constant - 30 * residual
    assert margin > Q("4203.72")
    print(f"Checked {len(rows)} rows with exact fractions")
    for label, value in [("B₀", constant), ("∑|hᵢ|", residual), ("B₀ − 30 ∑|hᵢ|", margin)]:
        whole, tail = divmod(value * 10**6 // 1, 10**6)
        print(f"{label} = {whole}.{tail:06d}…")


if __name__ == "__main__":
    check()
