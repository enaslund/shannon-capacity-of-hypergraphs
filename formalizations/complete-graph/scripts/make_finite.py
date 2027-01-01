"""Generate finite column certificates using only the Python standard library.

Input rows are from the oriented and finite column verifiers. Size 16 uses
the rows and prices in k16_and_activation/entropy_tags.py with the long
slot share chosen to equalize the three indicator costs. See Certificate.md.
"""

import sys
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from decimal import Decimal, getcontext, ROUND_CEILING
from math import lcm

sys.path.insert(0, str(Path(__file__).resolve().parent))
from make_cube import X, I, N, A, B, ZERO, F4, DEN, G, pack, normalize, matrices, ceil

ORIENTED = """
10 6.60745214 33512064 33006627 33481309 154845546055 150485091593 154580455037
rrssbcdee:prq483685,rqp483655 ABBBCDDEE:qrp432199,prq567228 rrABBCDEE:qrp447723,prq447677
rABBBCDEE:qrp710154 rsssabdee:qpr565264,rpq104016 rrrsbcdee:pqr563332 rABBCDDEE:qrp627983
sABBBCDEE:prq550579 rBBBCDDEE:prq99633,qrp404828 rssscddee:qpr423279 rsssabcde:qpr375555
rrssabcde:prq316393 rrBBCDDEE:prq119396,qrp161661 rsssbcdee:qpr295978
sABBCDDEE:prq251479,qrp33993 rrssabdee:prq225062 rrrsbddee:pqr141316,rqp26004
rrsscddee:rpq164332 AABBCDDEE:prq242963 rsssbddee:qpr142769 rrssbddee:pqr57069,rqp57070
rABBBDDEE:qrp136638 BBBCCDDEE:prq91874,qrp28415 rBBCCDDEE:qrp96193 rrABBDDEE:prq42260
sBBCCDDEE:prq31044,qrp4196 rBCCDDEEE:qrp47105

11 6.90114452 33458918 33111068 33430014 137532058750 134695287978 137296351845
rABBBCDDEE:qrp1517804 rrABBCDDEE:qrp554417,prq554400 rsssabcdee:qpr1536075
rrssabcdee:prq761704 rrrsbcddee:pqr768037 ABBBCCDDEE:qrp366992,prq447139
sABBBCDDEE:prq797371 rrssscddee:qpr388528,rpq388531 rABBCCDDEE:qrp400408
sABBCCDDEE:prq214516,qrp93911 rsssabddee:qpr399408,rpq26321 rBBBCCDDEE:prq17523,qrp265908
rrssabddee:prq148803 sBBBCCDDEE:prq127213 rrBBCCDDEE:prq73204,qrp73205 AABBCCDDEE:prq74471
rsssccddee:qpr4111

12 7.17319509 33460521 33148510 33390969 123653737149 121244662617 123116525845
rrsssabcdee:qpr162114,qrp707428 rrABBBCDDEE:qrp835772 sABBBBCDDEE:prq644321,qrp97341
sABBCCDDEEE:prq1170330 rABBCCDDEEE:qrp652703,prq116795 sABCCDDDEEE:prq414868,qrp77429
rABBBCCDDEE:qrp430587,prq65051 rrrABBCDDEE:prq499836 rrrssbcddee:prq444261
rrsssbcddee:qpr36732,qrp357186,rpq45126 sABBBCCDDEE:prq166083 sAABBCCDDEE:prq66005
rsABBCCDDEE:prq194154,qrp513119 ABBBBCCDDEE:qrp291667 ABBCCDDDEEE:qrp204694,prq99365
rABBBBCDDEE:qrp90697 rrsssabddee:qpr71444,qrp142490 rrABBCCDDEE:qrp196454,prq22505
rrBBBCCDDEE:qrp138495 AABBBCCDDEE:qrp43986,prq295448 rABBCDDDEEE:qrp45177,prq45169
sBBCCDDDEEE:prq106610,qrp1231 sBBBBCCDDEE:prq106521,qrp16092 rrrsabbcdee:pqr76329
rBBCCDDDEEE:prq15603,qrp21430 rrsssccddee:qrp57717 rrrBBCCDDEE:prq67671 rrrsbbcddee:pqr38164
rBBBBCCDDEE:prq14161,qrp13181 rrrsabbddee:pqr16350,rqp17567 rsBCCDDDEEE:qrp17845
rBCCCDDDEEE:prq4161,qrp971 BBCCCDDDEEE:prq2631 rrssccddeee:prq7468 rsCCCDDDEEE:prq9806
rsABBDDDEEE:prq3659

13 7.41969532 33437102 33182499 33380399 112017257043 110151465145 111601482135
sAABBCCDDEEE:prq2344551 sABBCCDDDEEE:prq1061705 rABBCCDDDEEE:qrp1243291
rsABBCCDDEEE:prq1417286,qrp782262 rsABCCDDDEEE:prq1290518 rsAABBCCDDEE:prq671188
AABBCCDDDEEE:prq399538 sABCCCDDDEEE:prq276714,qrp23935 ABBCCCDDDEEE:qrp160100,prq152447
rsBBCCDDDEEE:prq108567,qrp11826 sBBCCCDDDEEE:prq28155 rBBCCCDDDEEE:prq13119,qrp14798

14 7.64826916 33399289 33250272 33350439 102250044352 101210398808 101909087129
sAABBCCDDDEEE:prq2602240 rsAABBCCDDEEE:prq1869127 rsABBCCDDDEEE:prq1803226,qrp1621650
sABBCCCDDDEEE:prq887433 rABBCCCDDDEEE:qrp643024,prq67674 AABBCCCDDDEEE:prq414458
ssAABBCDDDEEE:prq14356,qrp4468 rsBBCCCDDDEEE:prq46360,qrp7926 ABBBCCCDDDEEE:qrp713
ssABCCCDDDEEE:prq3127,qrp973 ssBBCCCDDDEEE:prq1338 sBBBCCCDDDEEE:prq6676,qrp1364
rBBCCCDDDEEEE:qrp754 rssBBCCDDDEEE:prq209,qrp481 rBBBCCCDDDEEE:prq497,qrp844
rsAABBDDDEEEE:prq1082

15 7.86481038 33366752 33308136 33325112 94048049406 93657612567 93770662576
rsAABBCCDDDEEE:prq3836907 sAABBCCCDDDEEE:prq2496984,pqr168112
rsABBCCCDDDEEE:rqp292821,prq759921,pqr246854,qrp486849,qpr88732 ssAABBCCDDDEEE:pqr242998
sAABBCCDDDEEEE:prq101361 rAABBBCCDDDEEE:qrp111927,prq55493,pqr626
rsABBCCDDDEEEE:pqr931,qrp28078,qpr618 rssAABBCCDDEEE:prq46144
sABBCCCDDDEEEE:prq109567,qrp26705 rsAABBCCDDEEEE:prq36367 sABBBCCCDDDEEE:prq107070,pqr54930
rsAABBCDDDEEEE:prq163585 AABBBCCCDDDEEE:rqp25810,qrp53874,prq56028,pqr29803
rssABBCCDDDEEE:prq125084,pqr991 rABBBCCCDDDEEE:rpq50026,qrp79857,qpr2834,prq26075
AABBCCCDDDEEEE:prq35462,pqr281 rssABCCCDDDEEE:pqr541 ssAABBCDDDEEEE:prq3910
rrAABBBCDDDEEE:qpr2522 rsBBCCCDDDEEEE:prq4868,qrp18375 ssABCCCDDDEEEE:pqr1265
ssBBCCCDDDEEEE:prq625 rssBBCCCDDDEEE:qrp781 sAABBBBCDDDEEE:pqr1079 rrBBCCCDDDEEEE:qrp646
rrsBBCCCDDDEEE:prq9595 ABBBBCCCDDDEEE:pqr304 sBBBCCCDDDEEEE:prq5505 rrBBBCCCDDDEEE:qpr279
"""

SIXTEEN = """
BBBCCEEEEDDDDrs/13 BBCCCEEEDDDDrss/644 BBCCCEEEDDDDrrs/1384 BBCCCEEEEDDDDrs/1572
BBBCCCEEEEDDDDs/502 BBBCCCEEEEDDDDr/41 ABBBCEEEEDDDDrs/26 ABCCCEEEDDDDrss/32
ABBCCEEEDDDDrss/11866 ABBCCEEEDDDDrrs/9733 ABBCCEEEEDDDDrs/2824 ABBCCCEEEEDDDDs/14217
ABBCCCEEEDDDrss/84886 ABBCCCEEEDDDrrs/101726 ABBCCCEEEDDDDrs/439022 ABBBCCCEEEDDDDs/71422
ABBBCCCEEEDDDrr/2637 ABBBCCCEEEDDDDr/28515 ABBBCCCEEEEDDDD/9 AABBBEEEEDDDDrs/13
AABBCEEEDDDDrss/4531 AABBCEEEEDDDDrs/7467 AABBBCEEEEDDDDr/123 AABBCCEEDDDDrss/8280
AABBCCEEEEDDDDs/9086 AABBCCEEEDDDrss/412683 AABBCCEEEDDDDrs/647249 AABBCCCEEEDDDDs/617457
AABBBCCEEEDDDrr/11960 AABBCCCEEEEDDDD/3726 AABBBCCEEEDDDDr/54510 AABBCCCEEEDDDrs/5505578
AABBBCCCEEEDDDs/645453 AABBBCCCEEEDDDr/1249147 AABBBCCCEEEDDDD/44745 AABBBBCCCEEEDDD/6735
AAABBBCCCEEEDDD/186
"""

FINITE = """
17 8.269323 0.3339832 0.080998951 0.081595315
32333211/317132 32233211/291550 42233212/124606 22333210/83429 23333301/45259 22333201/44949
42223212/20334 22234201/15419 32333220/12363 31234111/10126 32224211/7967 41233121/7485
41233112/6125 22433201/5180 21334101/2901 12334200/1892 22324210/1133 21334110/780 31324111/410
32314211/246 33422311/151 41323121/149 41224112/116 41224121/89 42322221/80 21244010/77
32422211/32 12244200/20

18 8.459205 0.3343457 0.075806137 0.076699510
32333211/457374 42333212/97714 42233212/96456 32234211/75117 23333301/74770 42333221/64909
22334210/39700 32433211/37171 32333220/12044 22334201/11836 23433301/6726 42224212/6508
23433310/5392 22244201/3509 31334111/3494 41333112/2985 41234121/2540 31244111/664 13334300/409
21344101/380 12344200/231 21344110/71

19 8.640207 0.3346683 0.071221431 0.072356237
32334211/337945 42333212/180771 42333221/149977 33333311/72349 23334301/60486 33433311/50886
32433211/35025 43333312/31710 42234212/23049 23433310/16984 32334220/12643 23433301/10597
22344210/8184 32244202/3150 32244211/2821 41334112/2107 31344111/1123 13344300/193

20 8.812887 0.3349567 0.067140507 0.068471863
43333312/170589 42334212/167667 42334221/165652 33334311/136037 33433311/128651 32344211/114524
23344301/59010 32434211/57870

21 8.978169 0.3352184 0.063485250 0.064978908
43334312/409665 33434311/187709 33344311/129562 42344221/108932 42344212/96989 32444211/39870
23444310/20785 23444301/6488

22 9.137317 0.3354499 0.060199990 0.061822544
43344312/633043 33444311/260375 43434321/18623 43434312/17758 42444212/14264 43334312/14164
33534311/14070 53334322/8594 42344221/5281 42444221/4983 33344302/2401 24444401/2030
52344231/1785 32544211/1364 23544310/679 52344213/334 23544301/252

23 9.295075 0.3356543 0.057284942 0.059009542
43344312/305828 43444321/217350 43444312/140906 33544311/130524 53344322/123823 34444411/55153
33444311/26416

24 9.450700 0.3358210 0.054663872 0.056458134
43444321/187986 53344322/127134 43444312/96841 53444322/93066 33544311/80795 43345312/72837
44444412/69366 34544411/43022 43544321/31294 33644311/23336 34444411/19815 43434312/18675
43534321/10795 63434323/10389 43534312/10210 43634321/9507 43634312/9337 42544212/8149
63434332/7563 43435321/7451 44534421/6744 44633321/6556 42734212/5136 52345231/4591 42544221/4027
54434422/3858 52544222/3629 43544330/3331 63344323/2713 52444222/2668 72344233/2627 52444213/2258
24544410/1800 43435312/1727 52544231/1677 53444331/1636 43345303/1435 42355212/998 32545211/969
23744301/908 32744211/690 23545301/660 32744202/636 42445212/484 24544401/416 42355221/258

25 9.596985 0.3359975 0.052226532 0.054092891
53444322/226831 43445321/115679 44444412/104998 43445312/89539 43544321/81008 34544411/74684
53345322/65543 43644312/46184 54444422/34127 44544421/33848 33545311/27665 63444323/25431
43644321/25051 43355312/17917 34644311/14751 53544331/8976 43544312/4923 44544412/1423
43444321/1422
"""

SCALE = 10**12
ROLES = ('pqr','qpr','prq','rpq','qrp','rqp')
ROW = {'A': (X, I, A), 'B': (I, X, B)}
for c, i in zip('CDE', (1,2,3)):
    j = F4[i][i]
    ROW[c] = ((i,1), (j,1), (1,i,j))
ROW.update({s.lower(): (x,y,(0,0,0)) for s,(x,y,z) in ROW.items()})
ROW.update(r=(I,ZERO,N), s=(ZERO,I,N), o=(ZERO,ZERO,N), u=(ZERO,X,A), v=(X,ZERO,B),
           y=(ROW['C'][0],ZERO,ROW['C'][2]))


def word_of_counts(n, code):
    text, _, erase = code.partition('.')
    j,a,b,c,d,x,r,s = map(int,text)
    f,y = n-j-a-b-c-d, a+b-x
    h,k = min(a,x),min(b,y)
    word = 'r'*r + 's'*s + 'o'*(j-1-r-s) + 'u'*(a-h) + 'v'*(b-k)
    for ch, cnt, lost in zip('ABCDE', (h,k,c,d,f), map(int,erase or '00000'), strict=True):
        word += ch*(cnt-lost) + ch.lower()*lost
    return word


def read(text, oriented):
    head, *parts = text.splitlines()
    size, goal, *params = head.split()
    n = int(size)
    packets = []
    if oriented:
        a = [int(i)*10**4 for i in params[:3]]
        t = list(map(int,params[3:]))
        for item in ' '.join(parts).split():
            word, orders = item.split(':')
            for order in orders.split(','):
                packets.append((word,order[:3],int(order[3:])*120))
    else:
        share, s, l = [int(Q(i)*SCALE) for i in params]
        a = [(SCALE-share)//2]*2 + [share]
        t = [s,s,l]
        for item in ' '.join(parts).split():
            word, mass = item.split('/')
            if n != 16:
                word = word_of_counts(n, word)
            for order in ('pqr','qpr'):
                packets.append((word,order,int(mass)*(60 if n==16 else 600)))
    assert sum(a)==SCALE and sum(p[2] for p in packets)==DEN
    return n,int(Q(goal)*10**8),a,t,packets


def inputs():
    for rows in ORIENTED.strip().split('\n\n'):
        yield read(rows,True)
    yield read('16 8.070233 0.333568100388 0.0869441138 0.0871685934\n'+SIXTEEN,False)
    for rows in FINITE.strip().split('\n\n'):
        yield read(rows,False)


def experiments(n,packets,mats):
    for word, order, weight in packets:
        rows = [(X,X,N)] + [ROW[k] for k in word]
        assert len(rows)==n
        slots = [normalize(col,i==2,mats) for i,col in enumerate(zip(*rows))]
        split = lcm(*(cnt for cnt,_ in slots))
        assert weight%split==0
        for j in range(split):
            arms = [pick(j) for _,pick in slots]
            yield weight//split,ROLES.index(order),[arms['pqr'.index(c)] for c in order]


def prepare(n,theta,prices,packets,mats):
    trials = list(experiments(n,packets,mats))
    shapes = sorted({s for _,_,arms in trials for s,_,_,_ in arms},key=lambda s:(len(s),s))
    hist = [Counter() for _ in range(3)]
    for cnt,_,arms in trials:
        for i,(s,c,_,_) in enumerate(arms):
            hist[i][s,c]+=cnt
    ledgers = {}
    for s in shapes:
        d = min(len(s)-3,len([x for x in s if x]))
        assert d==len(s)-3 or d==1
        for i,H in enumerate(hist):
            size = sum(s)
            cost = d + Q(prices[i],SCALE)*(size-d)
            mass = sum(H[s,j] for j in range(1,len(s)+1))
            weight = int(Q(mass,DEN)*G/cost)
            fees = [ceil(Q(n*H[s,j]*G**2,DEN*weight*k)) if H[s,j] else 1
                    for j,k in enumerate(s,1)]
            ledgers[s,i] = weight,fees
    return trials,shapes,ledgers

LOG_SCALE = 10**17
OUT = Path(__file__).resolve().parents[1]/'CompleteGraph'/'Finite'


def log_up(a,b):
    x = (Decimal(a) / b).ln() * LOG_SCALE
    return int(x.to_integral_value(rounding=ROUND_CEILING)) + 1


def vector(parts, sep=', '):
    return '![' + sep.join(str(i) for i in parts) + ']'


def lane(arm,shapes):
    shape,mark,colors,matrix = arm
    assert mark == colors[0]
    # Index zero is replaced by the marked color in the actual trial.
    encoded = pack((0,) + colors[1:], 3)
    return f'(lane {shapes.index(shape)} {mark} {encoded:#x} {pack(sum(matrix,()),2):#x})'


def save(location,data):
    if not location.exists() or location.read_text() != data:
        location.write_text(data)


def generate(n,cap,a,t,packets,mats):
    trials,shapes,ledger = prepare(n,a,t,packets,mats)
    m = len(shapes)
    rows = []
    for mass, order, arms in trials:
        slots = ', '.join(lane(arm,shapes) for arm in arms)
        rows.append(f'  ⟨{mass}, {order}, {slots}⟩')
    boolean = vector('true' if len(s)==6 else 'false' for s in shapes)
    bases = []
    for s in shapes:
        colors = [0]*(n-sum(s)) + [i for i,k in enumerate(s,1) for _ in range(k)]
        bases.append(f'paint {pack(colors,3):#x}')
    bills = []
    overhead = 0
    total = 0
    for i in range(3):
        weights = vector(ledger[s,i][0] for s in shapes)
        expense = log_up(SCALE,t[i])
        overhead = max(overhead,a[i]*expense)
        factors = {}
        for s in shapes:
            factors[s] = [0] + [log_up(fee,G) if fee>1 else 0 for fee in ledger[s,i][1]]
        cert = vector((hex(pack(factors[s],60)) for s in shapes), ',\n     ')
        charges = sum(cnt*factors[arm[i][0]][arm[i][1]] for cnt,_,arm in trials)
        total += a[i]*charges
        bills.append(f"""def bill{i} : Bill {m} :=
  ⟨{a[i]}, {t[i]}, {expense},
   {weights},
   {cert}⟩""")
    x = ceil(Q(total+DEN*overhead,DEN*SCALE))
    goal = int(((Decimal(x)/LOG_SCALE).exp()*10**12).to_integral_value(rounding=ROUND_CEILING))
    assert goal <= cap*10**4
    definitions = '\n\n'.join(bills)
    entries = ',\n'.join(rows)
    data = f"""module

public import CompleteGraph.Finite.Tables

@[expose] public section

/-! Finite columns for n = {n}. Generated by scripts/make_finite.py. -/

namespace Shannon.Complete.FiniteColumns.K{n}

def palette : Palette {n} {m} :=
  ⟨{boolean},
   {vector(bases)}⟩

{definitions}

def deck : Deck {m} := [
{entries}
]

set_option maxHeartbeats 400000000
set_option maxRecDepth 100000

theorem rows : deck.all (fun t => decide (Good palette t)) = true := by decide +kernel
theorem left : Balanced palette deck Ticket.left bill0 := by decide +kernel
theorem middle : Balanced palette deck Ticket.middle bill1 := by decide +kernel
theorem right : Balanced palette deck Ticket.right bill2 := by decide +kernel
theorem prices : Affordable palette bill0 ∧ Affordable palette bill1 ∧ Affordable palette bill2 :=
  by decide +kernel
theorem final : Verified deck bill0 bill1 bill2 {x} {goal} := by decide +kernel

theorem verified : Checked palette deck bill0 bill1 bill2 {x} {goal} :=
  ⟨rows,left,middle,right,prices,final⟩

end Shannon.Complete.FiniteColumns.K{n}
"""
    save(OUT / f'K{n}.lean',data)
    print(f'{n:2d}  {len(trials):3d} tickets  {m:2d} shapes  {goal/10**12:.12f}',flush=True)
    return goal


def main():
    getcontext().prec = 75
    mats = [matrices(False),matrices(True)]
    bounds = [(n,generate(n,goal,a,t,rows,mats)) for n,goal,a,t,rows in inputs()]
    assert [n for n,_ in bounds] == list(range(10,26))
    imports = '\n'.join(f'public import CompleteGraph.Finite.K{n}' for n,_ in bounds)
    proofs = '\n\n'.join(f"""theorem upper_{n} : k {n} < {goal//10**12}.{goal%10**12:012d} := by
  have h := sound K{n}.verified
  norm_num [output] at h ⊢
  exact h""" for n,goal in bounds)
    save(OUT.parent / 'FiniteColumns.lean', f"""module

public import CompleteGraph.Finite.Sound
{imports}

@[expose] public section

/-! Small complete alphabets, using scripts/make_finite.py for the certificates. -/

namespace Shannon.Complete
open FiniteColumns

{proofs}

end Shannon.Complete
""")


if __name__ == '__main__':
    main()
