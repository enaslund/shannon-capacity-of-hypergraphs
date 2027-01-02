module

public import F5Lines.Letters

/-!
# Active columns of a marked block

Negate all digits in the marking construction. Thus 1 has rank 1, −1
has rank 4, and a marked symbol is 3 or 2 respectively. A column is
stored as five base-five digits, with row zero least significant.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Finset

abbrev Row := Fin 5
abbrev Column := Row → F

def flag (a : F) : Bool := a == 2 || a == 3

def undo (a : F) : F := if a = 2 then 4 else if a = 3 then 1 else a

def rank (a : F) : ℕ := (undo a).val

def sign (a : F) : ZMod 11 := if undo a = 4 then -1 else (undo a).val

theorem rank_le (a) : rank a ≤ 4 := Nat.le_of_lt_succ (ZMod.val_lt _)

def mask (p : Row → Bool) := (p 0).toNat + 2*(p 1).toNat + 4*(p 2).toNat +
  8*(p 3).toNat + 16*(p 4).toNat

def pack (x : Column) := (x 0).val + 5*(x 1).val + 25*(x 2).val + 125*(x 3).val + 625*(x 4).val

def col (n : ℕ) (i : Row) : F := ↑(n / 5^i.val)

theorem unpack (x : Column) : col (pack x) = x := by
  funext i
  apply ZMod.val_injective
  rw [col, ZMod.val_natCast]
  have h (i) := ZMod.val_lt (x i)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  fin_cases i <;> norm_num [pack] <;> omega

/-- Nonconstant columns of J, grouped by the mask of the marked rows.
Mask zero uses only the padding column. -/
def entries : ℕ → List ℕ
  | 0 => [0]
  | 1 => [33, 122, 133, 153, 522, 602, 633, 653, 753, 798,
          858, 1158, 1247, 2522, 2602, 2658, 2747, 3002, 3047, 3107]
  | 2 => [41, 114, 141, 165, 514, 610, 641, 665, 765, 794,
          866, 1166, 1239, 2514, 2610, 2666, 2739, 3010, 3039, 3111]
  | 3 => [37, 118, 137, 518, 637, 862, 1162, 1243, 2518, 2662, 2743, 3043]
  | 4 => [74, 81, 201, 205, 554, 570, 701, 705, 825, 834,
          846, 1199, 1206, 2554, 2570, 2699, 2706, 3050, 3059, 3071]
  | 5 => [57, 98, 177, 578, 677, 822, 1182, 1223, 2578, 2682, 2723, 3083]
  | 6 => [61, 94, 185, 590, 685, 814, 1186, 1219, 2590, 2686, 2719, 3091]
  | 7 => [818, 838, 842, 3063, 3067, 3087]
  | 8 => [274, 354, 370, 381, 401, 405, 999, 1001, 1005, 1025,
          1034, 1046, 1106, 2754, 2770, 2799, 2850, 2859, 2871, 2906]
  | 9 => [257, 277, 398, 478, 877, 922, 982, 1123, 2782, 2878, 2923, 2983]
  | 10 => [261, 285, 394, 490, 885, 914, 986, 1119, 2786, 2890, 2919, 2991]
  | 11 => [918, 1038, 1042, 2863, 2867, 2987]
  | 12 => [301, 305, 454, 470, 925, 934, 946, 1099, 2806, 2950, 2959, 2971]
  | 13 => [958, 1058, 1082, 2823, 2847, 2947]
  | 14 => [966, 1066, 1086, 2819, 2839, 2939]
  | 15 => [938, 942, 962, 1062, 2843, 2943, 2963, 2967]
  | 16 => [1274, 1354, 1370, 1499, 1754, 1770, 1799, 1850, 1859, 1871,
           1881, 1901, 1905, 2001, 2005, 2025, 2034, 2046, 2106, 2406]
  | 17 => [1257, 1277, 1377, 1422, 1482, 1782, 1898, 1978, 2123, 2378, 2423, 2483]
  | 18 => [1261, 1285, 1385, 1414, 1486, 1786, 1894, 1990, 2119, 2390, 2419, 2491]
  | 19 => [1418, 1863, 1867, 2038, 2042, 2487]
  | 20 => [1301, 1305, 1425, 1434, 1446, 1806, 1954, 1970, 2099, 2450, 2459, 2471]
  | 21 => [1458, 1823, 1847, 2058, 2082, 2447]
  | 22 => [1466, 1819, 1839, 2066, 2086, 2439]
  | 23 => [1438, 1442, 1462, 1843, 2062, 2443, 2463, 2467]
  | 24 => [1501, 1505, 1525, 1534, 1546, 1606, 2254, 2270, 2299, 2350, 2359, 2371]
  | 25 => [1623, 1658, 1747, 2158, 2247, 2282]
  | 26 => [1619, 1666, 1739, 2166, 2239, 2286]
  | 27 => [1538, 1542, 1662, 1743, 2162, 2243, 2363, 2367]
  | 28 => [1599, 1699, 1706, 2199, 2206, 2306]
  | 29 => [1558, 1582, 1682, 1723, 2182, 2223, 2323, 2347]
  | 30 => [1566, 1586, 1686, 1719, 2186, 2219, 2319, 2339]
  | _ => []

set_option maxHeartbeats 1500000 in
theorem classify {x : Column} (h : coarse x) : Flat x ∨
    ((∃ t, flag (x t) = true) ∧ pack x ∈ entries (mask (fun t => flag (x t)))) := by
  suffices ∀ a b c d : F, let e := -(a+b+c+d)
      coarse ![a, b, c, d, e] → (a = b ∧ a = c ∧ a = d ∧ a = e) ∨
      ((∃ t : Row, flag (![a, b, c, d, e] t) = true) ∧
        pack ![a, b, c, d, e] ∈ entries (mask fun t => flag (![a, b, c, d, e] t))) by
    have he : -(x 0+x 1+x 2+x 3) = x 4 := by
      have hh := h.1
      rw [Z, Fin.sum_univ_five] at hh
      exact (eq_neg_of_add_eq_zero_right hh).symm
    have h' := this (x 0) (x 1) (x 2) (x 3)
    simp only [he, eta5] at h'
    rcases h' h with a|a
    · left
      apply flat_iff.mpr
      funext t
      fin_cases t
      · rfl
      · exact a.1.symm
      · exact a.2.1.symm
      · exact a.2.2.1.symm
      · exact a.2.2.2.symm
    · exact .inr a
  simp only [coarse, Z, zeros, Fin.sum_univ_five]
  decide +kernel

theorem plain_column {x : Column} (h : coarse x) (hx : ∀ t, flag (x t) = false) : Flat x :=
  (classify h).resolve_right fun ⟨⟨i, hi⟩, _⟩ => by simp [hx] at hi

end Shannon.Lines.Mark
