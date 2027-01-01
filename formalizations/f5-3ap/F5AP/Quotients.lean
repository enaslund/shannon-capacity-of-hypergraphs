module

public import F5AP.Catalogue

/-!
# A seven-point quotient

Two punctured lines meet in one point. Group their seven letters into
four cells, then group ten four-letter words into four cells again.
We work directly with the sets of lifts, so the prices in the second
calculation include the common factor eight.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

/-- One hexadecimal digit for each (midpoint, first endpoint), starting
with (0,0) in the units place. The digit n means there is no completion. -/
def table (n code i j : ℕ) := (code >>> (4*(n*i+j))) % 16

namespace Seven

variable {T : Graph} (v : Global T)

def letters : List ℕ := [55, 29, 108, 86, 7, 23, 31]
def points := Catalogue.single v letters
  (table 7 0x6707774757077327476777173757077727670777157721430) (by decide +kernel)

/-- In addition to diagonals, endpoint pairs 12, 03, 13, 02 have
midpoints 0, 1, 2, 3 respectively. -/
def four : ℕ → ℕ → ℕ := table 4 0x3042123404134120

def classes : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1,2]
  | 2 => [3,4]
  | _ => [5,6]

def Q := (points v).group (n := 4) classes four
  (by dsimp only [points,Catalogue.single]; decide +kernel)
  (by dsimp only [points,Catalogue.single]; decide +kernel)

def Q4 := ((Q v).prod (Q v)).prod ((Q v).prod (Q v))

def fold : ℕ → List ℕ
  | 0 => [174]
  | 1 => [175,190,238]
  | 2 => [110,158,173]
  | _ => [46,142,172]

def inner := (Q4 v).group (n := 4) fold four
  (by dsimp only [Q4,Q,points,Catalogue.single,Catalogue.group,Catalogue.prod]; decide +kernel)
  (by dsimp only [Q4,Q,points,Catalogue.single,Catalogue.group,Catalogue.prod]; decide +kernel)

def cube := (inner v).prod ((inner v).prod (inner v))

def small := (points v).cells ((List.range 4).flatMap classes)
def ten := (Q4 v).cells ((List.range 4).flatMap fold)

local macro "verify" : tactic => `(tactic|
  (dsimp only [cube,inner,Q4,Q,points,Catalogue.prod,Catalogue.group,Catalogue.single]
   decide +kernel))

lemma inner_bound :
    1368576 + 3456 * val v (ten v) ≤ val v (ten v) ^ 3 := by
  have s : val v (ten v) ≤ val v ((inner v).cells (List.range 4)) :=
    (Q4 v).group_all
  have l₁ := (inner v).takeCol ((inner v).prod (inner v)) 5 2304 [5,21,37,53] s (by verify)
  have l := (inner v).takeCol (inner v) 3 24 [3,7,11,15] s (by verify)
  have l₂ := (inner v).takeRow ((inner v).prod (inner v)) 2 48 [35,39,43,47] l (by verify)
  have t := Catalogue.Bill.start (cube v) [38,41,42,46,54,50,57,56,58,63] 603648 (by verify)
  have u := (t.add _ l₂ (by verify)).run [49,30,45,52,27,11,15,25,14,22,26] 580608 (by verify)
  have h := ((u.add _ l₁ (by verify)).run [23,19,7,29,28,13] 184320 (by verify)).total
  change _ ≤ val v (ten v ×ˢ ten v ×ˢ ten v) at h
  rw [val_prod, val_prod] at h
  norm_num at h
  linarith only [h]

lemma outer_bound :
    1188 + 16 * val v (small v) + val v (ten v) ≤ val v (small v) ^ 4 := by
  have s : val v (small v) ≤ val v ((Q v).cells (List.range 4)) := (points v).group_all
  have a := (Q v).takeRow (Q v) 2 2 [8,9,10,11] s (by verify)
  have b := (Q v).takeCol (Q v) 2 2 [2,6,10,14] s (by verify)
  have l := ((Q v).prod (Q v)).takeRow ((Q v).prod (Q v)) 9 4 [152,153,154,155] a (by verify)
  have m := ((Q v).prod (Q v)).takeCol ((Q v).prod (Q v)) 9 4 [41,105,169,233] b (by verify)
  have t := Catalogue.Bill.start (Q4 v) [42,104,43,170,234,250,251,252,254] 112 (by verify)
  have u := (t.add _ m (by verify)).run [139,58,122,235,107] 64 (by verify)
  have r := (u.add _ l (by verify)).run [191,239,249,184] 56 (by verify)
  have j := r.add ((List.range 4).flatMap fold) (le_refl (val v (ten v))) (by verify)
  have h := (j.run
    [87,89,223,207,221,247,151,231,243,245,229,241,117,116,213,81,92,71,109,115,85,103,
     37,118,91,121,149,181,214,86,246,146,22,215,209,76,95,25,101,127,63,94,125,61,148,
     157,159,189,205,216,218,219,74,90,123,126,222,134,183,161,178,182,230,98,102,111,
     164,163,166,167,187,185,237] 956 (by verify)).total
  change _ ≤ val v ((small v ×ˢ small v) ×ˢ (small v ×ˢ small v)) at h
  rw [val_prod, val_prod] at h
  norm_num at h
  linarith only [h]

def bound : ℝ := 6.12494686893357107797644019726778068533

lemma lower : bound ≤ val v (pts letters) := by
  have p := inner_bound v
  have q := outer_bound v
  let r : ℝ := 8 * 15.17176692082321200259052876157517914131
  have h : r ≤ val v (ten v) := by
    by_contra! h
    have f := val_nonneg v (ten v)
    have g : 0 ≤ r - val v (ten v) := sub_nonneg.mpr h.le
    have k : 0 ≤ r^2 - 3456 + r * val v (ten v) + val v (ten v)^2 := by
      have h₁ : 0 ≤ r^2 - 3456 := by norm_num [r]
      have h₂ : 0 ≤ r := by norm_num [r]
      positivity
    have e : r^3 < 1368576 + 3456*r := by norm_num [r]
    linarith only [p,e,mul_nonneg g k]
  have sub : small v ⊆ pts letters := (points v).fits (by verify)
  refine le_trans ?_ (val_mono v sub)
  by_contra! h₀
  have f := val_nonneg v (small v)
  have k : 0 ≤ bound^3-16 + bound^2*val v (small v) + bound*val v (small v)^2 +
      val v (small v)^3 := by
    have h₁ : 0 ≤ bound^3-16 := by norm_num [bound]
    have h₂ : 0 ≤ bound := by norm_num [bound]
    positivity
  have e : bound^4 < 1188 + 16*bound + r := by norm_num [bound,r]
  linarith only [q,e,h,mul_nonneg (sub_nonneg.mpr h₀.le) k]

end Seven
end Shannon.Five

/-!
## The transition set and two return products

The same valuation prices the eight-point set in the pivot and in the
three product inequalities. A larger transition price improves the
pivot and weakens the resulting lower bounds on the other factors.
-/

namespace Shannon.Five.Eight
open Tensor

variable {T : Graph} (v : Global T)

def letters : List ℕ := [24,33,39,40,46,67,73,95]
def before : List ℕ := [0,3,26,28,29,51,77,79,100,101,103]
def back : List ℕ := [12,23,35,46,52,55,74,86,103,114,120]
def last : List ℕ := [46,102,120,51,118,81,0,23,16,97,28]

def lettersC := Catalogue.single v letters
  (table 8 0x7880888446878888285887888084812688823488888812388803481567888880)
  (by decide +kernel)

def beforeC := Catalogue.single v before
  (table 11 0xa89bbbbbbbbb9b102bb576bb8b145bb6bbbb7bbb0bb35bbb6a0b124bbb3b5b7bbbb6bb9b4bbbbbbbbb0b3bb57b6a8b342bb3b2bbbba81bb4b5b79bbb0)
  (by decide +kernel)

def backC := Catalogue.single v back
  (table 11 0xabbb32b65bb89a0bb34bb7bb8bb3b5bbb4b678bab0b21bbb6bbbbabbb0bb5bbbb8bbbb564bbbbbbbb10b3b65b7b9bb1b24b3bb5b7bab1bb23bbbb89b0)
  (by decide +kernel)

def lastC := Catalogue.single v last
  (table 11 0xabbb32b65bb89a0bb34bb7bb8bb3b5bbb4b678bab0b21bbb6bbbbabbb0bb5bbbb8bbbb564bbbbbbbb10b3b65b7b9bb1b24b3bb5b7bab1bb23bbbb89b0)
  (by decide +kernel)

def cube := (lettersC v).prod ((lettersC v).prod (lettersC v))

local macro "verify" : tactic => `(tactic|
  (dsimp +zetaDelta only [cube,lettersC,beforeC,backC,lastC,Catalogue.prod,Catalogue.single]
   decide +kernel))

set_option maxHeartbeats 4000000 in
lemma cube_bound :
    311 + 3*Seven.bound + 3*val v (pts letters) ≤ val v (pts letters) ^ 3 := by
  have g1 := (cube v).copy Seven.letters [149,157,213,141,85,165,277] (by decide)
    (by verify) (by verify) (by verify)
  have g2 := (cube v).copy letters [360,361,362,363,364,365,366,367] (by decide)
    (by verify) (by verify) (by verify)
  have g3 := (cube v).copy letters [176,177,178,179,180,181,182,183] (by decide)
    (by verify) (by verify) (by verify)
  have g4 := (cube v).copy Seven.letters [170,171,234,169,106,172,298] (by decide)
    (by verify) (by verify) (by verify)
  have g5 := (cube v).copy Seven.letters [338,339,346,337,330,340,354] (by decide)
    (by verify) (by verify) (by verify)
  have g6 := (cube v).copy letters [432,433,434,435,436,437,438,439] (by decide)
    (by verify) (by verify) (by verify)
  have b1 := Catalogue.Bill.start (cube v)
    [221,341,349,469,493] 5 (by verify)
  have b2 := b1.add _ g1 (by verify)
  have b3 := b2.run
    [397,13,21,77,461,333,421,29,93] 9 (by verify)
  have b4 := b3.add _ g2 (by verify)
  have b5 := b4.run
    [235,261,205,253,237,173,381,109] 8 (by verify)
  have b6 := b5.add _ g3 (by verify)
  have b7 := b6.run
    [125,137,138,189,129,162] 6 (by verify)
  have b8 := b7.add _ g4 (by verify)
  have b9 := b8.run
    [347,429,453,61,45,105] 6 (by verify)
  have b10 := b9.add _ g5 (by verify)
  have b11 := b10.run
    [1,3,49,65,113,451,456,15,328,491,497,506,50,2,115,450,58,67,114,122,186,258,66,132,187,131,191,134,
     135,207,142,214,230,152,136,200,143,208,264,80,87,160,159,216,151,150,231,206,245,197,246,249,193,242,194,195,
     250,252,111,175,174,238,232,104,241,272,215,217,220,153,201,209,296,233,239,371,369,377,372,323,322,379,393,396,
     9,425,41,42,457,394,458,465,404,17,25,89,401,411,11,418,10,18,26,459,403,19,27,90,91,81,154,283,
     83,466,467,474,483,331,345,378,489,428,43,74,76,107,139,147,145,203,227,267,202,210,82,490,509,53,5,73,
     117,148,155,211,274,218,321,373,69,325,329] 151 (by verify)
  have b12 := b11.add _ g6 (by verify)
  have b13 := b12.run
    [243,247,240,415,408,447,440,499,503,391,63,127,319,446,496,55,455,463,487,31,56,95,287,399,414,445,477,473,
     501,502,48,54,119,390,62,126,318,112,118,198,192,454,462,486,24,30,94,286,470,472,476,350,407,406,409,410,
     413,471,22,16,88,464,23,86,158,344,494,495,46,14,40,488,504,47,8,110,505,498,508,6,0,70,120,190,
     375,374,382,383,326,64,320,431,398,430,441,442,448,7,71,184,256,199,248,376,327,334,335,79,78,343,342,352,
     351,449,388,57,443,51,385,387,59,123,315,121,185,427] 126 (by verify)
  have h := b13.total
  rw [val_prod, val_prod] at h
  norm_num at h
  linarith only [h,Seven.lower v]

def bound : ℝ := 7.05083637603315826634561598206018921991

lemma lower : bound ≤ val v (pts letters) := by
  by_contra! h
  have f := val_nonneg v (pts letters)
  have k : 0 ≤ bound^2 - 3 + bound * val v (pts letters) + val v (pts letters)^2 := by
    have h₁ : 0 ≤ bound^2 - 3 := by norm_num [bound]
    have h₂ : 0 ≤ bound := by norm_num [bound]
    positivity
  have e : bound^3 < 311 + 3*Seven.bound + 3*bound := by norm_num [bound,Seven.bound]
  linarith only [cube_bound v,e,mul_nonneg (sub_nonneg.mpr h.le) k]

lemma line : val v (digits nz) ≤ val v (pts [1,2,3,4]) := by
  refine val_map v (fun t => (0,0,t)) ?_ (fun _ _ _ e => congrArg (fun x : Tri => x.2.2) e)
  have h : ∀ i, nz i = true → [1,2,3,4].any (fun j => pt j == (0,0,i)) = true := by decide
  simpa [digits,pts,List.any_eq_true] using h

def Return (D : List ℕ) : Prop :=
  38 + val v (digits nz) + Seven.bound + 2*val v (pts D) ≤
    val v (pts letters) * val v (pts D)

lemma before_bound : Return v before := by
  let C := (lettersC v).prod (beforeC v)
  have g1 := C.copy before [66,67,68,69,70,71,72,73,74,75,76] (by decide)
    (by verify) (by verify) (by verify)
  have g2 := C.copy before [55,56,57,58,59,60,61,62,63,64,65] (by decide)
    (by verify) (by verify) (by verify)
  have g3 := C.copy Seven.letters [23,30,34,24,12,28,45] (by decide)
    (by verify) (by verify) (by verify)
  have g4 := C.copy [1,2,3,4] [11,14,16,18] (by decide)
    (by verify) (by verify) (by verify)
  have b1 := Catalogue.Bill.mk (C := C) (by verify) g1
  have b2 := b1.add _ g2 (by verify)
  have b3 := b2.run
    [41] 1 (by verify)
  have b4 := b3.add _ g3 (by verify)
  have b5 := b4.run
    [20,31,32,26] 4 (by verify)
  have b6 := b5.add _ g4 (by verify)
  have b7 := b6.run
    [40,81,84,37,33,77,29,7,82,38,3,5,42,86,25,27,43,87,47,35,79,78,9,6,4,85,8,2,
     10,15,19,21,13] 33 (by verify)
  have h := b7.total
  rw [val_prod] at h
  norm_num at h
  unfold Return
  linarith only [h,line v,Seven.lower v]

lemma back_bound : Return v back := by
  let C := (lettersC v).prod (backC v)
  have g1 := C.copy back [66,67,68,69,70,71,72,73,74,75,76] (by decide)
    (by verify) (by verify) (by verify)
  have g2 := C.copy back [55,56,57,58,59,60,61,62,63,64,65] (by decide)
    (by verify) (by verify) (by verify)
  have g3 := C.copy Seven.letters [28,32,39,23,17,25,50] (by decide)
    (by verify) (by verify) (by verify)
  have g4 := C.copy [1,2,3,4] [11,18,13,20] (by decide)
    (by verify) (by verify) (by verify)
  have b1 := Catalogue.Bill.mk (C := C) (by verify) g1
  have b2 := b1.add _ g2 (by verify)
  have b3 := b2.run
    [43] 1 (by verify)
  have b4 := b3.add _ g3 (by verify)
  have b5 := b4.add _ g4 (by verify)
  have b6 := b5.run
    [41,85,86,42,82,38,33,77,27,5,34,37,8,78,81,30,83,3,4,19,87,16,1,9,26,79,15,2,
     10,31,7,35,12,21,24,29,51] 37 (by verify)
  have h := b6.total
  rw [val_prod] at h
  norm_num at h
  unfold Return
  linarith only [h,line v,Seven.lower v]

lemma last_bound : Return v last := by
  let C := (lettersC v).prod (lastC v)
  have g1 := C.copy last [66,67,68,69,70,71,72,73,74,75,76] (by decide)
    (by verify) (by verify) (by verify)
  have g2 := C.copy last [55,56,57,58,59,60,61,62,63,64,65] (by decide)
    (by verify) (by verify) (by verify)
  have g3 := C.copy Seven.letters [28,32,39,23,17,25,50] (by decide)
    (by verify) (by verify) (by verify)
  have g4 := C.copy [1,2,3,4] [11,18,13,20] (by decide)
    (by verify) (by verify) (by verify)
  have b1 := Catalogue.Bill.mk (C := C) (by verify) g1
  have b2 := b1.add _ g2 (by verify)
  have b3 := b2.run
    [43] 1 (by verify)
  have b4 := b3.add _ g3 (by verify)
  have b5 := b4.add _ g4 (by verify)
  have b6 := b5.run
    [41,85,86,42,82,38,33,77,27,5,34,37,8,78,81,30,83,3,4,19,87,16,1,9,26,79,15,2,
     10,31,7,35,12,21,24,29,51] 37 (by verify)
  have h := b6.total
  rw [val_prod] at h
  norm_num at h
  unfold Return
  linarith only [h,line v,Seven.lower v]

end Shannon.Five.Eight
