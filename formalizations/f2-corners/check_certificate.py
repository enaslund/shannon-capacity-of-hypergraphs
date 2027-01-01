"""Independent integer check of the certificate. Run with Python 3.9 or later."""

from collections import Counter
from functools import cache
from pathlib import Path


def literals(name):
    source = (Path(__file__).parent / "F2Corners" / "Data.lean").read_text()
    body = source.split(f"def {name} : List ℕ := [")[1].split("]")[0]
    return [s.strip() for s in body.split(",")]


def pairs(t):
    x, y, z = t
    return (y, z), (x, z), (x, y)


def table(name):
    result = {}
    nums = literals(name)
    assert len(nums) == 96
    for i, num in enumerate(nums):
        assert num.startswith("0x")
        for group in num[2:].split("_"):
            if group == "0":
                continue
            assert len(group) == 18
            code = int(group, 16)
            j = code % 256
            assert (i, j) not in result
            result[i, j] = code >> 18, (code >> 16) % 4, (code >> 8) % 256
    return result


def check_support(rows):
    tables = [table(axis + "Table") for axis in ("yz", "xz", "xy")]
    for i, tab in enumerate(tables):
        assert tab.keys() == {pairs(t)[i] for t in rows}
    candidates = 0
    for x, y in tables[2]:
        for z in range(96):
            t = (x, y, z)
            if (y, z) not in tables[0] or (x, z) not in tables[1]:
                continue
            candidates += 1
            edges = [tab[p] for tab, p in zip(tables, pairs(t))]
            price = sum(e[0] for e in edges)
            if t in rows:
                assert price == 3 * 2**52
                level = min(e[1] for e in edges)
                assert all(d != level or u == v for (_, d, u), v in zip(edges, t))
            else:
                assert price > 3 * 2**52
    print(len(rows), "rows,", candidates, "triples with all three pairs present")


# For 0 ≤ a/b ≤ 1/3, compute 2 atanh(a/b) in units of 1/U.
# Flooring the first 30 terms loses less than 60 units. The tail
# is bounded by 2 U / (61 * 3^61 * (1 - 1/9)) < 1 unit.
U = 10**24


def series(a, b):
    return 2 * sum((U * a**j) // (j * b**j) for j in range(1, 60, 2))


@cache
def log2(n):
    assert n > 0
    k = n.bit_length() - 1
    s = series(n - 2**k, n + 2**k)
    d = series(1, 3)
    return k * U + s * U // (d + 61), k * U + (s + 61) * U // d + 1


def check_entropies(rows):
    n = sum(rows.values())
    assert n == 10**8

    def entropy(f):
        counts = Counter()
        for t, m in rows.items():
            counts[f(t)] += m
        return [n * log2(n)[i] - sum(m * log2(m)[1 - i] for m in counts.values())
                for i in (0, 1)]

    joint = entropy(lambda t: t)
    singles = [entropy(lambda t: t[i]) for i in range(3)]
    pair = [entropy(lambda t: pairs(t)[i]) for i in range(3)]
    by = entropy(lambda t: (t[1] // 6) % 2)
    cz = entropy(lambda t: t[2] // 6)
    bz = entropy(lambda t: (t[2] // 6) % 2)
    lower = sum(p[0] for p in pair) - 2 * joint[1]
    demand = sum(p[1] for p in singles + pair) - 3 * joint[0]
    width = [by[i] + cz[i] - bz[1 - i] for i in (0, 1)]
    slack = 3 * width[0] - demand
    margin = U * lower - width[1] * (log2(353915)[1] - log2(100000)[0])
    assert width[0] > 0 and slack > 0 and margin > 0
    print("3D - A >", (slack * 10**12 - 1) // (n * U), "× 10⁻¹² bits")
    print("L - D log₂(3.53915) >", (margin * 10**12 - 1) // (n * U**2), "× 10⁻¹² bits")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    rows = {}
    for s in literals("rows"):
        fields = s.split("_")
        assert list(map(len, fields)) == [2, 2, 2, 8] and all(v.isdigit() for v in fields)
        x, y, z, m = map(int, fields)
        assert max(x, y, z) < 96 and ((x // 6) ^ (y // 6)) == z // 6
        assert m > 0 and (x, y, z) not in rows
        rows[x, y, z] = m
    assert list(rows) == sorted(rows)
    check_support(rows)
    check_entropies(rows)
