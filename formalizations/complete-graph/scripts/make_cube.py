"""Rebuild CompleteGraph/CubeData.lean with the Python standard library.

Only the table of 51 denominator-30 patterns comes from
recursion-web-master/code/upper_bounds/verify_rank_discounts.py.
All matrix, histogram, and price checks are repeated by the Lean kernel.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import lcm
from pathlib import Path

# The digits in each word are j,a,b,c,d,x,r,s. Multiplicities sum to 10^7.
DATA = """
46744431 772701
46844420 1022074
74445434 327944
84444444 724314
47744430 104568
46645431 461878
46844421 622993
65545533 302449
64545433 195697
46744521 78943
47744431 63028
55545523 183489
55645432 250576
65644533 415986
45745422 119785
74744534 136949
64844422 361358
55744432 214400
55645523 108603
56644432 271500
46744422 61570
56644531 261505
74544443 160202
65544533 196580
54645423 114280
46744430 32924
65744432 176441
44655422 72719
45655422 138535
65744624 77058
44745422 64190
75544534 57585
55645522 222784
65544524 39651
54555423 154352
56744432 98862
56644623 47086
54655423 123884
56644441 40357
74545434 34213
45555522 79237
46844520 135209
64744533 208158
46645422 12740
56744431 14836
44556422 39672
56744531 292386
47744530 16618
74644443 25157
45546522 24144
64844624 237830
"""
G = 10**16
Z = Q('1.23458313')
R = Q('2.4691662611')
PRICE = Q('42.106768139')
DEN = 120 * 10**7
ALPHABET = 7
ROWS = 30
ZERO = (0, 0)
X, I, N, A, B = (1, 0), (0, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)
F4 = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))


def pack(v, width):
    assert all(0 <= x < (1 << width) for x in v)
    return sum(x << (i * width) for i,x in enumerate(v))


def scale(v, c):
    return tuple(F4[x][c] for x in v)


def dot(x, y):
    a = 0
    for i,j in zip(x,y,strict=True):
        a ^= F4[i][j]
    return a


def act(m, v):
    return tuple(dot(row, v) for row in m)


def representatives(long):
    if long:
        return [N,A,B]+[(1,i,F4[i][i]) for i in (1,2,3)]
    return [X,I]+[(i,1) for i in (1,2,3)]


def matrices(long):
    pts = representatives(long)
    d = len(pts[0])
    scaled = {scale(v,c):i for i,v in enumerate(pts) for c in (1,2,3)}
    ans = {}
    for cols in permutations(pts,d):
        for cs in product((1,2,3),repeat=d-1):
            matrix = tuple(zip(*(scale(v,c) for v,c in zip(cols,(1,)+cs))))
            order = tuple(scaled.get(act(matrix,v)) for v in pts)
            if None not in order and len(set(order))==len(pts):
                ans[order] = matrix
    return ans


def ordinary(word):
    j,a,b,c,d,x,r,s = map(int,word)
    f = ROWS-j-a-b-c-d
    h,k = min(a,x),min(b,a+b-x)
    rows = ([(I,ZERO,N)]*r+[(ZERO,I,N)]*s+[(ZERO,ZERO,N)]*(j-r-s)
            +[(X,I,A)]*h+[(ZERO,X,A)]*(a-h)+[(I,X,B)]*k+[(X,ZERO,B)]*(b-k))
    for t,n in enumerate((c,d,f),1):
        inv = F4[t][t]
        rows += [((t,1),(inv,1),(1,t,inv))]*n
    assert len(rows)==ROWS
    return rows


def normalize(column, long, mats):
    """Sort the frequencies. For either field automorphism retain a
    linear map taking sorted directions to the required original rays."""
    pts = representatives(long)
    pre = Counter(column)
    vec = [pre[p] for p in pts]
    shape = tuple(sorted(vec))
    assert any(shape)
    all_mats = mats[long]
    opt = [{},{}]
    for order in permutations(range(len(pts))):
        if tuple(vec[i] for i in order)!=shape:
            continue
        mark = order.index(0)+1
        colors = tuple(order.index(pts.index(x))+1 if x in pts else 0 for x in column)
        for parity in (0,1):
            # Frobenius exchanges the final two rays in either set.
            goal = tuple(len(pts)*2-3-i if parity and i>=len(pts)-2 else i for i in order)
            if goal not in all_mats:
                continue
            m = all_mats[goal]
            coefficient = act(m,pts[mark-1])[0]
            m = tuple(scale(v,F4[coefficient][coefficient]) for v in m)
            assert act(m,pts[mark-1])==pts[0]
            if not long:
                m = (m[0]+(0,),m[1]+(0,),(0,0,0))
            opt[parity][mark] = (shape,mark,colors,m)
    count = shape.count(vec[0])
    assert all(opt)
    def choose(j):
        possible = opt[j%2]
        if len(possible)==count:
            return possible[sorted(possible)[j%count]]
        assert count==2 and len(possible)==1 and set(opt[0]).isdisjoint(opt[1])
        return next(iter(possible.values()))
    return count,choose


def experiments(source=DATA):
    mats = [matrices(False),matrices(True)]
    result = []
    for line in source.splitlines():
        if not line.strip():
            continue
        word,weight = line.split()
        rows = ordinary(word)
        slots = [normalize(col,i==2,mats) for i,col in enumerate(zip(*rows))]
        split = lcm(*(n for n,_ in slots))
        assert 60%split == 0
        for j in range(split):
            l,m,r = [pick(j) for _,pick in slots]
            v = int(weight)*(60//split)
            result.append((v,l,m,r))
            x,y,z = r[3]
            result.append((v,m,l,(*r[:3],(x,z,y))))
    assert sum(t[0] for t in result)==DEN
    return result


def ceil(q):
    return -(-q.numerator//q.denominator)


def lane(slot,shapes):
    shape,mark,colors,matrix = slot
    return f'(lane {shapes.index(shape)} {mark} {pack(colors,3):#x} {pack(sum(matrix,()),2):#x})'


def generate():
    tickets = experiments()
    shapes = sorted({slot[0] for _,*slots in tickets for slot in slots},key=lambda s:(len(s),s))
    assert len(shapes)==22 and len(shapes[15])==5 and len(shapes[16])==6
    marginals = [Counter() for _ in range(3)]
    for mass,*slots in tickets:
        for i,(s,j,_,_) in enumerate(slots):
            marginals[i][s,j]+=mass
    assert marginals[0]==marginals[1]
    prices = {}
    height,density = 0,0
    lines = []
    for s in shapes:
        dim = len(s)-3
        counts = [ROWS-sum(s),*s]+[0]*(6-len(s))
        p = marginals[0 if dim==2 else 2]
        total = sum(p[s,j] for j in range(ALPHABET))
        weight = (G*Q(total,DEN)/(dim+Z*Q(sum(s),ROWS))).__floor__()
        factors = []
        for j in range(ALPHABET):
            fee = 1
            if p[s,j]>0:
                fee = ceil(Q(ROWS*p[s,j]*G**2,DEN*weight*counts[j]))
                prices[s,j] = fee
            factors.append(fee-1)
        height += (4-dim)*weight*dim
        density += (4-dim)*weight*sum(s)
        lines.append(f'⟨{pack(counts,5):#x}, {weight}, {pack(factors,64):#x}⟩')
    moment = 0
    entries = []
    for mass,*slots in tickets:
        term = mass
        for s,j,_,_ in slots:
            term *= prices[s,j]
        moment += term
        entries.append('  ⟨'+', '.join([str(mass)]+[lane(slot,shapes) for slot in slots])+'⟩')
    assert height + Z*Q(density,ROWS) <= 3*G
    assert R * density <= ROWS*height
    assert moment <= DEN*G**3*Z*PRICE
    out = Path(__file__).resolve().parents[1]/'CompleteGraph'/'CubeData.lean'
    out.write_text("""module

public import CompleteGraph.CubeTable

@[expose] public section

/-!
# Exact data for the cube-root estimate

Generated by scripts/make_cube.py. The proofs below check the data by
kernel reduction. The generator is not used when building the project.
-/

namespace Shannon.Complete.Trial.Table

def shapes : Shape → Profile :=
  ![""" + ',\n    '.join(lines) + """]

def deck : List Ticket := [
""" + ',\n'.join(entries) + """
]

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

theorem checked_counts : Counts shapes := by decide +kernel
theorem checked_arithmetic : Arithmetic shapes deck := by decide +kernel
theorem checked_rows : deck.all (fun t => decide (Good shapes t)) = true := by decide +kernel
theorem checked_left : Balance shapes deck Ticket.a false := by decide +kernel
theorem checked_middle : Balance shapes deck Ticket.b false := by decide +kernel
theorem checked_right : Balance shapes deck Ticket.c true := by decide +kernel

theorem verified : Checked shapes deck :=
  ⟨checked_counts, checked_rows, checked_left, checked_middle, checked_right, checked_arithmetic⟩

end Shannon.Complete.Trial.Table
""")
    print(len(entries),'trials,',len(shapes),'shapes')
    print('height',height,'density',density,'moment',moment)


if __name__=='__main__':
    generate()
