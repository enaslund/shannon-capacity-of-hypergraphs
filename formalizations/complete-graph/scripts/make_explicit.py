"""Generate exact log-cost certificates for denominator-30 mixtures.

Each AT_n vector is a witness for the log cost near n on the original
51 patterns. MIXED was chosen near n=7000. WEIGHTS is the skew vector.
Decimal logarithms propose bounds, each checked by integer Taylor
inequalities in Lean. No optimizer or decimal library enters the proof.
"""

import sys
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from make_cube import G, DEN, ALPHABET, ceil, pack
from make_skew import prepare, U, V, WEIGHTS

MIXED = [
    776833, 1003287, 330839, 717028, 104261, 464890, 621581, 304600,
    195801, 76621, 62321, 185633, 251785, 418479, 122755, 137030,
    359213, 219783, 109827, 271191, 62120, 263390, 161429, 197908,
    115693, 29188, 169725, 73583, 139556, 77606, 64940, 57960,
    223936, 40108, 155357, 99297, 47617, 124984, 40522, 36158,
    79972, 136333, 214176, 11099, 15799, 40164, 290793, 17648,
    20995, 24446, 233740,
]

AT_26 = [
    754893, 1082049, 316605, 750763, 101387, 452795, 627825, 298055,
    201919, 88606, 56083, 174981, 249732, 410818, 104083, 140612,
    367354, 186652, 103725, 282837, 59005, 253449, 155362, 193335,
    108607, 44437, 206126, 69300, 135827, 74824, 61105, 56795,
    221966, 37761, 153086, 96634, 44857, 120830, 40044, 23537,
    76738, 115497, 181902, 22798, 16802, 37726, 292542, 30066,
    43806, 22943, 250519,
]

AT_60 = [
    766314, 1035820, 323820, 732967, 107452, 459323, 627840, 301765,
    199443, 82597, 55215, 180398, 251179, 415138, 113202, 139195,
    363080, 202866, 106832, 277921, 60571, 258469, 158438, 195839,
    112186, 35977, 187630, 71476, 137867, 76231, 63041, 57462,
    223341, 38945, 154495, 97967, 46249, 123063, 40334, 29648,
    78433, 126639, 198250, 17219, 17067, 38961, 290788, 23651,
    32245, 23702, 241449,
]

AT_150 = [
    771506, 1026814, 327248, 724946, 98221, 462202, 622314, 303332,
    197957, 79705, 60734, 182958, 251658, 416974, 117699, 138320,
    361108, 210849, 108297, 275091, 61317, 260855, 159898, 196936,
    113893, 32401, 178928, 72506, 138757, 76900, 63964, 57739,
    223803, 39510, 155036, 98602, 46913, 124059, 40446, 32693,
    79207, 125727, 205980, 14393, 16765, 39548, 290439, 26533,
    26790, 24065, 237464,
]

AT_450 = [
    774273, 1014514, 329106, 720745, 101050, 463672, 621730, 304085,
    196998, 78122, 61527, 184343, 251820, 417862, 120223, 137749,
    360079, 215320, 109090, 273316, 61726, 262155, 160689, 197486,
    114822, 30619, 174206, 73064, 139204, 77264, 64466, 57871,
    223962, 39817, 155266, 98952, 47275, 124568, 40495, 34415,
    79614, 130872, 210183, 12775, 16425, 39866, 290448, 22356,
    23823, 24261, 235431,
]

AT_2400 = [
    776159, 1004869, 330382, 717977, 104650, 464594, 621498, 304497,
    196169, 77020, 62155, 185293, 251826, 418353, 122057, 137252,
    359424, 218557, 109633, 271832, 62014, 263060, 161234, 197812,
    115462, 29529, 170921, 73446, 139474, 77515, 64814, 57942,
    223973, 40030, 155355, 99203, 47526, 124885, 40518, 35675,
    79881, 136166, 213110, 11570, 16015, 40085, 290646, 17641,
    21752, 24397, 234152,
]

FACTOR = 10**8
SCALE = 10**17
BASE = Path(__file__).resolve().parents[1] / 'CompleteGraph' / 'Explicit'


def pricings(weights, u, v, r):
    tickets, shapes, params, prices = prepare(weights, Q(u, FACTOR), Q(v, FACTOR))
    h, total = [0, 0], [0, 0]
    for shape, (weight, _) in zip(shapes, params):
        i = int(len(shape) == 6)
        h[i] += (2+i)*weight
        total[i] += sum(shape)*weight
    s = ceil(Q((r*total[0]-FACTOR*30*h[0])*u, 30*G*FACTOR))
    assert (r*total[1]-FACTOR*30*h[1])*v + 60*G*s*FACTOR <= 0
    log_prices = {key: int((D(fee)/G).ln()*SCALE)+2 for key, fee in prices.items()}
    assert min(log_prices.values()) > 0
    logs = [pack([log_prices.get((shape, j), 0) for j in range(ALPHABET)], 64)
            for shape in shapes]
    fees = [sum(t[0]*log_prices[t[i][0], t[i][1]] for t in tickets) for i in (1, 2, 3)]
    p = ceil(Q(fees[0]+fees[1], DEN))
    q = ceil(Q(fees[2], DEN))
    x, y = (int((D(z)/FACTOR).ln()*SCALE)-2 for z in (u, v))
    a = p+q-(2*x+y)//3
    b = (2*q-p-D(2)*(y-x)/3)*(y-x)/(3*SCALE**2)
    beta = D(x+2*y)/(3*SCALE)
    return tickets, params, logs, s, x, y, p, q, a, b, beta


def mixed_table(tickets, params):
    values = ',\n    '.join(f'({w}, {f:#x})' for w, f in params)
    masses = [str(t[0]) for t in tickets]
    packed = ',\n  '.join(', '.join(masses[i:i+10]) for i in range(0, len(masses), 10))
    return f'''def parameters : Shape → ℕ × ℕ :=
  ![{values}]

def profiles (s : Shape) : Profile := ⟨(shapes s).counts, (parameters s).1, (parameters s).2⟩

def masses : List ℕ := [
  {packed}]

def tickets := Skew.reweight deck masses

theorem ok : Admissible profiles tickets where
  counts := checked_counts
  rows := Skew.preserve checked_rows masses
  left := by decide +kernel
  middle := by decide +kernel
  right := by decide +kernel
  mass := by decide +kernel
'''


def skew_table():
    return '''open Skew

theorem ok : Admissible profiles tickets :=
  ⟨Skew.verified.counts, Skew.verified.rows, Skew.verified.left, Skew.verified.middle,
    Skew.verified.right,
    Skew.verified.arithmetic.1⟩
'''


def make(name, weights, u, v, r, A, B, c):
    tickets, params, logs, s, x, y, p, q, a, b, beta = pricings(weights, u, v, r)
    assert (D(a)/SCALE).exp() < D(A)
    assert b >= 0 and D(A)*b <= D(B)
    assert beta + b/2 <= D(c) and beta+b <= D('0.4055')
    assert y <= 4055*SCALE//10000 and v+r <= 4*FACTOR
    values = ',\n    '.join(hex(z) for z in logs)
    table = mixed_table(tickets, params) if name != 'Tail' else skew_table()
    sources = ('CompleteGraph.CubeData\npublic import CompleteGraph.SkewTable'
               if name != 'Tail' else 'CompleteGraph.SkewData')
    bound = int(D(A)*10**12)
    assert D(bound)/10**12 == D(A)
    shift = D(r)/FACTOR
    text = f'''module

public import CompleteGraph.Explicit.Checks
public import CompleteGraph.Explicit.Rate
public import {sources}

@[expose] public section

/-! Generated by scripts/make_explicit.py. -/

namespace Shannon.Complete.Trial.Table.Explicit.{name}
open Arms.Numeric (asReal)
open Real

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

{table}
def logs : Logs :=
  ![{values}]

theorem valid_logs : GoodLogs profiles logs := by decide +kernel

theorem verified_inputs :
    Inputs profiles tickets ({u}/10^8) ({v}/10^8) ({r}/10^8) ({s}/10^8)
      (asReal {x}) (asReal {y})
      (asReal {p}) (asReal {q}) := by
  have h := prices (P := profiles) (u := {u}) (v := {v})
    (r := {r}) (s := {s}) (by decide +kernel)
  refine ⟨ok,by norm_num,by norm_num,by norm_num,h.1,h.2,
    lower_log {u} {x} (by decide +kernel),
    lower_log {v} {y} (by decide +kernel),?_,
    short_fee valid_logs {p} (by decide +kernel),
    long_fee valid_logs {q} (by decide +kernel)⟩
  norm_num [asReal,Arms.Numeric.scale]

set_option maxHeartbeats 600000 in
theorem bound {{n : ℕ}} (hn : 4 ≤ n) (hl : 0.4055 ≤ log ((n:ℝ)-{shift})) :
    k n ^ 3 < ((n:ℝ)-{shift}) * ({A} + {B}/(log ((n:ℝ)-{shift})-{c})) := by
  have h := verified_inputs
  rw [show ({r}:ℝ)/10^8 = {shift} by norm_num] at h
  have m : (4:ℝ) ≤ n := by exact_mod_cast hn
  apply rate h hn
  · apply upper_exp {a} {bound} (by decide +kernel)
    · norm_num [base,asReal,Arms.Numeric.scale]
    · norm_num
  · norm_num [correction,asReal,Arms.Numeric.scale]
  · norm_num [correction,asReal,Arms.Numeric.scale]
  · norm_num [beta,correction,asReal,Arms.Numeric.scale]
  · linarith only [m]
  · exact lt_of_lt_of_le (by norm_num [asReal,Arms.Numeric.scale]) hl
  · exact lt_of_lt_of_le (by norm_num) hl
  · exact le_trans (by norm_num [beta,correction,asReal,Arms.Numeric.scale]) hl

end Shannon.Complete.Trial.Table.Explicit.{name}
'''
    path = BASE / f'{name}.lean'
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 75
        make('At26', AT_26, 122820469, 125257044, 247220000,
             '42.074323237', '0.105507476', '0.219904')
        make('At60', AT_60, 120731731, 129747057, 247720000,
             '41.996005559', '0.384393605', '0.240988')
        make('At150', AT_150, 119252645, 133121375, 248100000,
             '41.950011975', '0.585021567', '0.256392')
        make('At450', AT_450, 118036305, 135998568, 248420000,
             '41.918518741', '0.751280304', '0.269218')
        make('At2400', AT_2400, 116819703, 138955128, 248760000,
             '41.892994343', '0.918365576', '0.282102')
        make('Mixed', MIXED, 116284620, 140277890, 248900000,
             '41.883706775', '0.992067381', '0.287771')
        make('Tail', WEIGHTS, int(U*FACTOR), int(V*FACTOR), 249990000,
             '41.852738837631', '1.518773872', '0.327708')
