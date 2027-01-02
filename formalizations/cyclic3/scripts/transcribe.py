#!/usr/bin/env python3
"""Translate certificate.json into compact Lean inputs.

The output is data and ordinary applications of proved checking lemmas.
No part of this script is used by Lake or trusted by the proof.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from contextlib import contextmanager
from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path

out = Path(__file__).resolve().parents[1] / 'Shannon' / 'Certificate'


@contextmanager
def module(name, check):
    """Render the whole file before writing or comparing its bytes."""
    with StringIO() as buf:
        yield buf
        data = buf.getvalue().encode('utf-8')
    path = out / name
    if path.exists() and path.read_bytes() == data:
        print(name, 'matches')
    elif check:
        raise SystemExit(f'{name} does not match the transcription')
    else:
        path.write_bytes(data)
        print('Wrote', name)


def branch(tree, side):
    """Recover the split position from the two sets of ordinary leaves."""
    if isinstance(tree, str):
        assert tree.endswith('**')
        assert int(tree[0]) == 1 + (side ^ (tree.count('1', 1) % 2))
        return [tree[1:-2]], None
    gate, x, y, z = tree
    assert gate == 'A' and z == '-'
    m = None
    if x[0] == '+':
        _, x, m = x
    a, left = branch(x, side)
    b, right = branch(y, side)
    i, = [j for j in range(len(a[0]))
          if all(s[j] == '0' for s in a) and all(s[j] == '1' for s in b)]
    if m:
        assert m[:-2] == '0' + min(b)
    return a + b, (i, m[-2:] if m else None, left, right)


def common(l, r):
    """Pair the tags while checking that the two price expressions coincide."""
    if l is None:
        assert r is None
        return None
    i, a, ll, lr = l
    j, b, rl, rr = r
    assert i == j
    assert (a is None) == (b is None)
    if a:
        assert a.count('*') == b.count('*') <= 1
    return i, (a, b) if a else None, common(ll, rl), common(lr, rr)


def plan(block):
    dims, (gate, root, a, b) = block
    n = len(dims) - 3
    assert dims == 'A' + n * 'B' + 'PP' and gate == 'A' and root == '0' * len(dims)
    masks, l = branch(a, 0)
    other, r = branch(b, 1)
    assert masks == other and len(set(masks)) == 2**n
    return common(l, r)


def print_plan(t, depth=0):
    if t is None:
        return 'tip'

    def tag(s):
        x, y = s.replace('*', '3')
        return f'({x},{y})'

    i, m, l, r = t
    a = f'(some ({tag(m[0])},{tag(m[1])}))' if m else 'none'
    if l is None and r is None:
        return f'(fork {i} {a} tip tip)'
    nl = '\n' + (2 * depth + 4) * ' '
    return f'(fork {i} {a}{nl}{print_plan(l,depth+1)}{nl}{print_plan(r,depth+1)})'


def write_plans(plans, check=False):
    with module('Trees.lean', check) as f:
        f.write('''module

public import Shannon.Plans

/-! Five adaptive trees, transcribed by `scripts/transcribe.py`. Digit 3 is a wildcard. -/

@[expose] public section
namespace Shannon.Marker
open Plan

''')
        for j, t in enumerate(plans, 1):
            f.write(f'def tree{j} : Plan :=\n  {print_plan(t)[1:-1]}\n\n')
            f.write(f'theorem tree{j}_ok : tree{j}.ok := by decide +kernel\n\n')
        f.write('end Shannon.Marker\n')


@dataclass(frozen=True)
class Mon:
    """Positive coefficient and a list of variable indices, negated for inverses."""

    c: Q = Q(1)
    v: tuple[int, ...] = ()

    def __mul__(self, t):
        if isinstance(t, list):
            return [self * a for a in t]
        return Mon(self.c*t.c, self.v + t.v)


def var(i):
    return Mon(Q(1), (i,))


def canon(v):
    exponent = Counter()
    for i in v:
        exponent[abs(i)] += 1 if i > 0 else -1
    return tuple(sorted((i, e) for i, e in exponent.items() if e))


one, two = Mon(), Mon(Q(2))
w, lam, sig, r = map(var, range(1, 5))


def dot(f, x, y):
    return f[0] * x + f[1] * y


def byte(n, k):
    assert 0 <= n < 256
    return n << (8*k)


class Profiles:
    """Map the source profiles and forms to the two lists of Lean contacts.

    Slots 1–4 represent 1/t, λ, σ and 1/p. Starting at slot 5, alternate
    pairs of binary and signed contact coordinates. A reflected binary
    profile refers to the same pair. For (a,b,b), the second coordinate
    carries the combined frequency 2b/(a+2b).
    """

    def __init__(self, counts):
        self.positions = {}
        self.columns = {i: i for i in range(1, 5)}
        self.low = {1: Q(10**15, 1902864213691959), 2: Q(1, 2), 3: Q(1, 2), 4: Q(1, 3)}
        self.shared = []
        self.samples = 0
        self.forms = {(False, 0): (one, lam), (True, 0): (sig, one)}
        next_slot = [0, 0]
        index = 4
        for j, (a, b, z) in enumerate(counts):
            assert z in (0, b)
            signed = z != 0
            b += z
            i = next_slot[signed]
            next_slot[signed] += 1
            self.positions[index] = (signed, i)
            index += 1
            if not signed:
                self.positions[index] = (signed, i)
                index += 1
            k = 2*i + int(signed)
            assert 0 < a <= 2**27 and 0 < b <= 2**27
            self.samples += ((a-1) + ((b-1) << 27)) << (54*k)
            u = 2*k + 5
            if signed:
                self.shared.append(u+1)
            p, q = Q(a, a+b), Q(b, a+b)
            self.low[u], self.low[u+1] = p, q
            self.columns[2*j+5], self.columns[2*j+6] = u, u+1
            self.forms[signed, i+1] = (Mon(p, (-u,)), Mon(q, (-u-1,)))

    def convert(self, i):
        return self.columns[abs(i)] * (1 if i > 0 else -1)

    def contact(self, index, signed):
        s, i = self.positions[index]
        assert s == signed
        k = 4*i + 2*int(signed) + 5
        return i, var(k), var(k+1)

    def form(self, index, signed):
        if index in (3, 4, 5):
            assert signed == (index == 5)
            j = 0
        else:
            j = self.contact(index-3, signed)[0]+1
        return j, self.forms[signed, j]

    def parity(self, a, b, f, steps):
        i, Y = self.form(a, False)
        j, Z = self.form(b, True)
        k, F = self.form(f, True)
        d, y, z = [one], dot(Y, [two], [two]), dot(Z, [one], [two])
        code = []
        for step in steps:
            if len(step) == 1:
                t, = step
                assert 1 <= t <= 10**6
                h = Q(t, 10**6)
                v = (1-h*h)/2
                A, B = Mon(1-v), Mon(v)
                y, z = (A*y + B*z + Mon(v, (-2,))*d,
                        A*z + B*y + Mon((1-h)**2/2, (-2,))*d)
                d = Mon(h)*d
                code.append(f'.flow {t}')
            else:
                u, x, v = step
                l, D, E = self.contact(u, False)
                m, G = self.form(x, False)
                n, H = self.form(v, False)
                y, z = dot(G, D*y+E*d, E*z), dot(H, D*z, E*y)
                d = D*d
                code.append(f'.bit {l} {m} {n}')
        expr = f".parity {i} {j} {k} [{', '.join(code)}]"
        return expr, (Mon(Q(3))*w*w*w*w)*dot(F, d, y)

    def marker(self, t, args, diff):
        """Read form choices in postorder and store them in heap order."""
        tree, inds, choices = args
        length = (len(choices)-1)//2
        assert choices[:length] == choices[length:-1]
        it = iter(choices[:length])
        if diff:
            assert choices[-1] == 5
            a, b = one, []
        else:
            ix, *inds = inds
            p, a, y = self.contact(ix, True)
            b = [y]
        contacts = [self.contact(i, False) for i in inds]
        u = sum(byte(i, j) for j, (i, _, _) in enumerate(contacts))
        forms = 0

        def walk(node, heap):
            nonlocal forms
            if node is None:
                return one, b
            i, marks, left, right = node
            idx, d, e = contacts[i]
            zl, L = walk(left, 2*heap+1)
            zr, R = walk(right, 2*heap+2)
            assert canon(zl.v) == canon(zr.v)
            j, G = self.form(next(it), False)
            if diff:
                assert j == idx+1
            forms += byte(j, heap)
            extra = []
            if marks:
                cost = r if '*' in marks[0] else r*r
                extra = [e*zl*cost*a]
            return d*zl, dot(G, d*L + extra, e*R)

        D, part = walk(t, 0)
        assert next(it, None) is None
        C = [D*r*r*a]
        if diff:
            return f'.slope {tree} {u:#x}', C + var(-3)*part
        j, F = self.form(choices[-1], True)
        return f'.finite {tree} {p} {j} {u:#x} {forms:#x}', dot(F, C, part)

    def row(self, row, plans):
        kind, *args = row
        if kind == 'pbound':
            return '.tags', [Mon(Q(3), (1, 1, -4))]
        if kind == 'parity':
            return self.parity(*args)
        if kind == 0:
            (i,), (f,) = args
            if i == 1:
                j, F = self.form(f, True)
                return f'.edge {j}', [F[1]]
            signed, k = self.positions[i]
            _, a, b = self.contact(i, signed)
            j, F = self.form(f, signed)
            return f'.contact {str(signed).lower()} {k} {j}', dot(F, [a], [b])
        if kind == 'diff':
            return self.marker(plans[args[0]-1], args, True)
        return self.marker(plans[kind-1], row, False)


# Log estimates only suggest witnesses. Every bound is checked by
# integer powers in Shannon/LogGrid.lean.
getcontext().prec = 60
unit = 2**72
offset = 128*unit
log2 = Decimal(2).ln()


def hint(q):
    x = Decimal(q.numerator)/q.denominator
    return offset + int((x.ln()/log2*unit).to_integral_value(rounding='ROUND_FLOOR')) - 2


class Account:
    def __init__(self, profile):
        self.profile = profile
        self.powers = Counter()
        self.score = 0
        self.entries = []
        self.paid = 0

    def charge(self, expr, poly, amounts):
        n = sum(amounts)
        code = 0
        for j, (mon, m) in enumerate(zip(poly, amounts, strict=True)):
            assert 0 < m < 2**56
            k = hint(mon.c*n/m)
            assert 0 <= k < 2**80
            self.score += (k-offset)*m
            code += ((m << 80)+k) << (136*j)
            for i in mon.v:
                self.powers[abs(i)] += m if i > 0 else -m
        self.entries.append((f'({expr}, {n},\n      {code:#x})', len(poly)))

    def include(self, row, plans):
        (spec, payments) = row
        expr, poly = self.profile.row(spec, plans)
        # The source collects equal exponent vectors. Pay every separate
        # occurrence, splitting each multiplicity in proportion to its
        # coefficient and assigning the integral remainder to the last one.
        groups = defaultdict(list)
        for j, mon in enumerate(poly):
            groups[canon(mon.v)].append(j)
        amounts = [0]*len(poly)
        for exps, total in payments:
            key = canon(self.profile.convert(i) for i in exps)
            js = groups.pop(key)
            cost = sum(poly[j].c for j in js)
            for j in js[:-1]:
                amounts[j] = round(total*poly[j].c/cost)
            amounts[js[-1]] = total - sum(amounts[j] for j in js[:-1])
            self.paid += 1
        assert not groups
        assert sum(amounts) == sum(m for _, m in payments)
        self.charge(expr, poly, amounts)

    def close(self):
        print(len(self.entries), 'rows,', self.paid, 'payments,',
              sum(n for _, n in self.entries), 'expanded terms')
        print('target exponent', self.powers[1])
        assert self.powers[1] == 9999999999999034
        gain = sum(max(0, self.powers[i]) for i in self.profile.shared)
        print(len(self.profile.shared), 'shared sign coordinates, log₂ gain', gain)
        for i, z in sorted(self.powers.items()):
            if z > 0:
                self.charge(f'.fix {i} true', [Mon(self.profile.low[i], (-i,))], [z])
            elif z < 0:
                self.charge(f'.fix {i} false', [var(i)], [-z])
        assert not any(self.powers.values())
        print(f'Log₂ lower bound {self.score}/{unit} = {self.score/unit:.10f}')
        assert self.score > 0


def batches(entries, limit=800):
    parts = []
    size = 0
    for p, n in entries:
        if size+n > limit or len(parts) >= 100:
            yield parts
            parts = []
            size = 0
        parts.append(p)
        size += n
    if parts:
        yield parts


def write_data(account, check=False):
    with module('Data.lean', check) as f:
        f.write('''module

public import Shannon.Checker
meta import Shannon.Checker
import Mathlib.Tactic.Eval

/-!
# Frequencies, comparisons and integer payments

Transcribed by `scripts/transcribe.py`. Each record gives the comparison,
the sum of the multiplicities and the packed payments in expansion order.
The compiler suggests a subtotal. Its validity and every field are
checked by kernel reduction in `verify`.
-/

@[expose] public section
namespace Shannon.Certificate

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

''')
        f.write(f'def samples : Samples := unpack {account.profile.samples:#x}\n\n')
        names = []
        for j, group in enumerate(batches(account.entries)):
            f.write(f'def rows{j} : List Packet :=\n  [')
            f.write(',\n   '.join(group))
            f.write(']\n\n')
            f.write(f'def sum{j} : Checked samples :=\n  verify samples rows{j} '
                    f'(eval% totals (batch samples rows{j})) (by decide +kernel)\n\n')
            names.append(f'sum{j}')
        f.write('def subtotals : List (Checked samples) :=\n  [')
        f.write(',\n   '.join(', '.join(names[i:i+8]) for i in range(0, len(names), 8)))
        f.write(']\n\ntheorem verified : target < capacity Cyclic3 :=\n'
                '  conclude samples subtotals (by decide +kernel)\n\n'
                'end Shannon.Certificate\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, help='source certificate.json')
    parser.add_argument('--check', action='store_true',
                        help='compare both Lean modules byte for byte without writing')
    args = parser.parse_args()
    c = json.loads(args.certificate.read_text(encoding='utf-8'))
    assert c['blocks'][0] == ['A', ['A', '0', '1', '2']]
    plans = [plan(t) for t in c['blocks'][1:]]
    profiles = Profiles(c['counts'])
    account = Account(profiles)
    for row in c['rows']:
        account.include(row, plans)
    account.close()
    write_plans(plans, args.check)
    write_data(account, args.check)


if __name__ == '__main__':
    main()
