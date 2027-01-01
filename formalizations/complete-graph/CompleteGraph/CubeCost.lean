module

public import CompleteGraph.CubeLaw

@[expose] public section

/-!
# The rank discount and the fractional cost

The common indicator price is z/(n-r). With the two integer slope
checks the three reference costs sum to at most three for all n ≥ 4.
-/

noncomputable section
namespace Shannon.Complete.Trial.Table
open Finset

def z : ℝ := 1.23458313
def discount : ℝ := 2.4691662611
def slope : ℝ := 42.106768139
def price (n : ℕ) := z / (n-discount)

theorem z_pos : 0 < z := by norm_num [z]

theorem price_pos {n : ℕ} (hn : 4 ≤ n) : 0 < price n := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos z_pos (by unfold discount; linarith)

theorem price_lt {n : ℕ} (hn : 4 ≤ n) : price n < 1 := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  unfold price z discount
  rw [div_lt_iff₀ (by linarith)]
  linarith

variable {P : Profiles} {d : Deck}

def cost (hc : Counts P) (n : ℕ) (b : Bool) :=
  height (law hc b) long * (1-price n) + density (law hc b) * n * price n

theorem cost_pos (h : Checked P d) {n : ℕ} (hn : 4 ≤ n) (b : Bool) :
    0 < cost h.counts n b := by
  have hH : 0 < H P b := by
    cases b
    · exact h.arithmetic.2.1
    · exact h.arithmetic.2.2.1
  rw [cost,height_eq,density_eq]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (div_pos (Nat.cast_pos.mpr hH) scale_pos) (sub_pos.mpr (price_lt hn)))
    (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) scale_pos.le)) (Nat.cast_nonneg _)) (price_pos hn).le)

theorem cost_sum (h : Checked P d) {n : ℕ} (hn : 4 ≤ n) :
    cost h.counts n false + cost h.counts n false + cost h.counts n true ≤ 3 := by
  let a := (HH P:ℝ)/scale
  let u := (UU P:ℝ)/(30*scale)
  have hs := scale_pos
  have h1 : a + u*z ≤ 3 := by
    have he : (HH P:ℝ)*30*10^8 + (UU P:ℝ)*123458313 ≤ 3*(scale:ℝ)*30*10^8 := by
      exact_mod_cast h.arithmetic.2.2.2.1
    unfold a u z
    field_simp
    linarith only [he]
  have h2 : u*discount ≤ a := by
    have he : (UU P:ℝ)*24691662611 ≤ (HH P:ℝ)*30*10^10 := by
      exact_mod_cast h.arithmetic.2.2.2.2.1
    unfold a u discount
    field_simp
    linarith only [he]
  have he : price n * (n-discount) = z :=
    div_mul_cancel₀ _ (by
      have : (4:ℝ) ≤ n := by exact_mod_cast hn
      unfold discount
      linarith)
  have hh : a*(1-price n) + u*n*price n ≤ 3 := by
    linarith only [h1,mul_le_mul_of_nonneg_right h2 (price_pos hn).le,
      congrArg (fun y => u*y) he]
  simp only [cost,height_eq,density_eq]
  refine le_trans (le_of_eq ?_) hh
  unfold a u HH UU
  push_cast
  ring

theorem moment_sum (h : Checked P d) :
    (∑ i : Index d, mix d i *
      ((law h.counts false).factor (d.get i).a.shape (d.get i).a.mark *
       (law h.counts false).factor (d.get i).b.shape (d.get i).b.mark *
       (law h.counts true).factor (d.get i).c.shape (d.get i).c.mark)) ≤ slope * z := by
  have e (i : Index d) : mix d i *
      ((law h.counts false).factor (d.get i).a.shape (d.get i).a.mark *
       (law h.counts false).factor (d.get i).b.shape (d.get i).b.mark *
       (law h.counts true).factor (d.get i).c.shape (d.get i).c.mark) =
        (term P (d.get i):ℝ) / (den * (scale:ℝ)^3) := by
    simp only [mix,law,term,Nat.cast_mul]
    ring
  simp_rw [e]
  rw [← sum_div,← Nat.cast_sum,← total_eq d (term P)]
  have he : (total d (term P):ℝ)*10^17 ≤ (den:ℝ)*scale^3*42106768139*123458313 := by
    exact_mod_cast h.arithmetic.2.2.2.2.2
  rw [div_le_iff₀ (mul_pos den_pos (pow_pos scale_pos _))]
  unfold slope z
  linarith only [he]

theorem affine {n : ℕ} (hn : 4 ≤ n) :
    slope * z / price n < 42.10676814*(n:ℝ) - 103.96861125 := by
  have hx : (4:ℝ) ≤ n := by exact_mod_cast hn
  have he : slope * z / price n = slope * (n-discount) := by
    unfold price
    rw [div_div_eq_mul_div,mul_right_comm, mul_div_cancel_right₀ _ z_pos.ne']
  rw [he]
  unfold slope discount
  linarith

end Shannon.Complete.Trial.Table
