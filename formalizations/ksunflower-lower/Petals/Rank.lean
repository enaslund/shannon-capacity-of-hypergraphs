module

public import Petals.Prefix

/-!
# The block update

We only need fair bits. In this case the nonlinear part can be taken
to be −(M r + 2 r |r|)/K. The term in |r| pays for the dependence of
M on the block when comparing two rows.
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Block
open Real Finset

structure Parameters (K : ℝ) (m : ℕ) where
  b : ℝ
  large : 4 ≤ K
  short : (m : ℝ) ≤ K/2
  b0 : 0 ≤ b
  b1 : b ≤ 1
  balance : b*K + 1/2 = K
  low : 3/4 ≤ b^m
  high : b^m ≤ 4/5

namespace Parameters

variable {m : ℕ} {K : ℝ} (P : Parameters K m) {r t a : ℝ} {z w : Word m}

include P in
lemma pos : 0 < K := by linarith [P.large]

def q := P.b ^ m

def M (z : Word m) := dev P.b z + 3 * √K

/-- Lower bound on the fraction of the weighted interval length that survives. -/
def factor (z : Word m) := max 0 (P.q - (144 * dev P.b z + 6 * P.M z) / K)

def Good (z : Word m) : Prop := 0 < P.factor z

def F (z : Word m) (r : ℝ) :=
  (P.q - (P.M z + 2 * |r|) / K) * r + Y P.b z

/-- A one-sided upper bound on the slope in the input rank. -/
def slope (z : Word m) (r : ℝ) := P.q - (P.M z + 3 * |r| / 2) / K

/-- A uniform lower bound on the slope throughout [−a,a]. -/
def lower (z : Word m) (a : ℝ) := P.q - (P.M z + 4 * a) / K

lemma q_range : 3/4 ≤ P.q ∧ P.q ≤ 4/5 := ⟨P.low, P.high⟩

lemma M_nonneg (z : Word m) : 0 ≤ P.M z :=
  add_nonneg (dev_nonneg z) (by positivity)

lemma good_bound (hz : P.Good z) : 144 * dev P.b z + 6 * P.M z ≤ 4/5 * K := by
  have h := sub_pos.mp ((lt_max_iff.mp hz).resolve_left (lt_irrefl _))
  exact ((div_lt_iff₀ P.pos).mp h).le.trans (mul_le_mul_of_nonneg_right P.q_range.2 P.pos.le)

lemma lower_pos (hz : P.Good z) (ha : a ≤ K/36) :
    1/2 ≤ P.lower z a := by
  have : (P.M z + 4*a)/K ≤ 1/4 := by
    rw [div_le_iff₀ P.pos]
    linarith only [P.good_bound hz, dev_nonneg (b := P.b) z, ha, P.pos]
  unfold lower
  linarith only [this, P.q_range.1]

lemma slope_range (hz : P.Good z) (hr : |r| ≤ K/36) :
    1/2 ≤ P.slope z r ∧ P.slope z r ≤ 4/5 := by
  constructor
  · refine (P.lower_pos hz hr).trans ?_
    unfold lower slope
    gcongr <;> linarith [P.pos, abs_nonneg r]
  · exact (sub_le_self _ (div_nonneg
      (add_nonneg (P.M_nonneg z) (by positivity)) P.pos.le)).trans
      P.q_range.2

private lemma secant (h : t ≤ r) (hr : |r| ≤ a) (ht : |t| ≤ a) :
    3*|r| * (r-t) ≤ 4*(|r| * r - |t| * t) ∧ |r| * r - |t| * t ≤ 2*a*(r-t) := by
  have hb : |r| * r - |t| * t ≤ 2*a*(r-t) := by
    have h1 : (|r| - |t|)*t ≤ (r-t)*a := calc
      _ ≤ abs (|r| - |t|) * |t| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (r-t)*a := by
        have hh := abs_abs_sub_abs_le r t
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
        exact mul_le_mul hh ht (abs_nonneg _) (sub_nonneg.mpr h)
    linarith only [h1, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)]
  refine ⟨?_,hb⟩
  rcases le_total r 0 with hr' | hr'
  · rw [abs_of_nonpos hr', abs_of_nonpos (h.trans hr')]
    nlinarith
  rw [abs_of_nonneg hr']
  rcases le_total t 0 with ht' | ht'
  · rw [abs_of_nonpos ht']
    nlinarith [sq_nonneg (r+2*t)]
  rw [abs_of_nonneg ht']
  nlinarith

lemma compare_same (z : Word m) (h : t ≤ r) (hr : |r| ≤ a) (ht : |t| ≤ a) :
    P.lower z a * (r-t) ≤ P.F z r - P.F z t ∧
    P.F z r - P.F z t ≤ P.slope z r * (r-t) := by
  obtain ⟨u,v⟩ := secant h hr ht
  have hK := P.pos
  unfold F lower slope
  constructor <;> field_simp <;> linarith only [u,v]

lemma strict (hz : P.Good z) (hr : |r| ≤ K/36) (ht : |t| ≤ K/36)
    (h : t < r) : P.F z t < P.F z r :=
  sub_pos.mp ((mul_pos (by linarith [P.lower_pos hz (a := K/36) le_rfl] :
    0 < P.lower z (K/36)) (sub_pos.mpr h)).trans_le (P.compare_same z h.le hr ht).1)

lemma abs_F_le (hz : P.Good z) (hr : |r| ≤ K/36) :
    |P.F z r| ≤ P.q * |r| + dev P.b z := by
  let c := P.q - (P.M z + 2 * |r|)/K
  have hc : 0 ≤ c := by
    have hl := P.lower_pos hz hr
    apply le_trans (by norm_num : (0:ℝ) ≤ 1/2) (hl.trans _)
    unfold c lower
    gcongr <;> linarith [P.pos, abs_nonneg r]
  have hc' : c ≤ P.q := sub_le_self _ (div_nonneg
    (add_nonneg (P.M_nonneg z) (by positivity)) P.pos.le)
  refine (abs_add_le (c*r) (Y P.b z)).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
  exact abs_Y_le z

lemma next_le (hz : P.Good z) (ha : a ≤ K/36) : P.q*a + dev P.b z ≤ K/36 := by
  have hq := P.q_range
  have h0 : 0 ≤ P.q := by linarith
  linarith only [P.pos, P.good_bound hz, P.M_nonneg z,
    mul_le_mul_of_nonneg_left ha h0,
    mul_le_mul_of_nonneg_right hq.2 P.pos.le]

lemma closed (hz : P.Good z) (hr : |r| ≤ K/36) : |P.F z r| ≤ K/36 :=
  (P.abs_F_le hz hr).trans (P.next_le hz hr)

private lemma change_block (z w : Word m) (hr : |r| ≤ K/36)
    {g : ℝ} (hg : g ≤ loss P.b w z) :
    P.F z r - P.F w r ≤
      (1 + |r|/K) * loss P.b z w - (1 - |r|/K)*g := by
  have e : |P.M w - P.M z| ≤ loss P.b z w + loss P.b w z := by
    rw [M,M,add_sub_add_right_eq_sub,abs_le]
    constructor <;> linarith only [dev_sub P.b0 z w,dev_sub P.b0 w z]
  have aux : (P.M w - P.M z)*r ≤ (loss P.b z w + loss P.b w z)*|r| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right e (abs_nonneg r))
  have hK := P.pos
  have h1 := mul_le_mul_of_nonneg_right hg (show 0 ≤ K - |r| by linarith only [hr,hK])
  have h2 := congrArg (K * ·) (Y_sub (b := P.b) z w)
  unfold F
  field_simp
  linarith only [aux,h1,h2]

/-- Compare a reference row with a competitor. One may use any gain
between zero and the entire favorable part of the block. -/
lemma compare (hw : P.Good w)
    (hr : |r| ≤ K/36) (ht : |t| ≤ K/36)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ loss P.b w z) :
    P.F z r - P.F w t + (1 - |r|/K)*g ≤
      P.slope z r * max (r-t) 0 + (1+|r|/K)*loss P.b z w +
        max (r-t) 0 / K * (loss P.b z w + g) := by
  rcases lt_or_ge r t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero, zero_div, zero_mul]
    linarith only [P.change_block z w hr hg', P.strict hw ht hr h]
  rw [max_eq_left (sub_nonneg.mpr h)]
  have hs := (P.compare_same z h hr ht).2
  have hb := P.change_block z w ht hg'
  have he : |t| ≤ |r| + (r-t) := by
    have h1 := abs_sub_abs_le_abs_sub t r
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at h1
    linarith
  have h0 := add_nonneg (loss_nonneg P.b0 z w) hg
  have hK := P.pos
  have he' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hK.le) h0
  rw [add_div] at he'
  simp only [div_eq_mul_inv] at hb he' ⊢
  linarith only [hs,hb,he']

end Parameters
end Shannon.Petals.Block
