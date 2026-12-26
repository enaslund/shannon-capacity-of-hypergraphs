module

public import Shannon.Target
public import Shannon.Logarithm

@[expose] public section

/-!
# A row of the product certificate

An Estimate is a derivation of a lower bound in bits. It describes the
evaluation of an output block separately from its embedding into the
parent product. The physical embedding is proved in the schedule modules.
-/

noncomputable section

namespace Shannon.Six

open Tensor Set

variable {T : Graph} {V : Global T} {h x : ℝ → ℝ}

/-- Lower estimates from positive weights, multiplication, addition
with a choice of shares, and either reading of an ordered gate. -/
inductive Estimate (V : Global T) (h : ℝ → ℝ) : ℝ → ℝ → Prop where
  | input {a e : ℝ} (ha : 0 < a) (he : e ≤ rightBound a) : Estimate V h a e
  | mul {a b u v : ℝ} (A : Estimate V h a u) (B : Estimate V h b v) :
      Estimate V h (a*b) (u+v)
  | add {n : ℕ} {a u w : Fin n → ℝ} (hn : 0 < n)
      (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (A : ∀ i, Estimate V h (a i) (u i)) :
      Estimate V h (∑ i, a i) (∑ i, w i * (u i + rightBound (1 / w i)))
  | ordered {a b u v p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
      (A : Estimate V h a u) (B : Estimate V h b v) :
      Estimate V h (Binary.S V a b) (h p + p*u + (1-p)*v)
  | single {a b u : ℝ} (A : Estimate V h a u) (hb : 0 < b) :
      Estimate V h (Binary.S V a b) u

private theorem retain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ≤ Binary.S V a b := by
  rw [Binary.homogeneity V ha.le hb, Binary.section_one]
  have l := (le_max_left _ _).trans ((Binary.bounds V).lower (a/b) (div_pos ha hb).le)
  simpa [mul_div_cancel₀ _ hb.ne'] using mul_le_mul_of_nonneg_left l hb.le

theorem Estimate.sound (M : MinProfile (Binary.s V) h x) {a e : ℝ}
    (E : Estimate V h a e) : 0 < a ∧ e ≤ rightBound a := by
  induction E with
  | input ha he => exact ⟨ha, he⟩
  | mul _ _ A B =>
    refine ⟨mul_pos A.1 B.1, ?_⟩
    rw [rightBound, Real.log_mul A.1.ne' B.1.ne', add_div]
    exact add_le_add A.2 B.2
  | add hn hw hs _ A =>
    have : Nonempty (Fin _) := ⟨⟨0, hn⟩⟩
    exact ⟨Finset.sum_pos (fun i _ => (A i).1) Finset.univ_nonempty,
      weighted_log_sum (fun i => (A i).1) hw hs (fun i => (A i).2)⟩
  | ordered hp _ _ A B =>
    refine ⟨A.1.trans_le (retain A.1 B.1), le_trans ?_ (Binary.profile_lower V M hp A.1 B.1)⟩
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left A.2 hp.1.le))
      (mul_le_mul_of_nonneg_left B.2 (sub_pos.mpr hp.2).le)
  | single _ hb A =>
    have ha := retain (V := V) A.1 hb
    exact ⟨A.1.trans_le ha, A.2.trans (div_le_div_of_nonneg_right
      (Real.log_le_log A.1 ha) (Real.log_pos (by norm_num)).le)⟩

/-- Once the output is known to fit inside a physical product, each
factor is charged just once. In particular, the two sides of a signed
step can have different orders. -/
theorem Estimate.product_row (M : MinProfile (Binary.s V) h x) {a e : ℝ}
    (E : Estimate V h a e) {n : ℕ} {factor : Fin n → Graph} {cost : Fin n → ℝ}
    (fits : a ≤ ∏ i, V.val (factor i))
    (price : ∀ i, rightBound (V.val (factor i)) ≤ cost i) :
    e - ∑ i, cost i ≤ 0 := by
  obtain ⟨ha,he⟩ := E.sound M
  have hm := div_le_div_of_nonneg_right (Real.log_le_log ha fits)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [Real.log_prod (fun i _ => (V.pos (factor i)).ne'), Finset.sum_div] at hm
  exact sub_nonpos.mpr (he.trans (hm.trans (Finset.sum_le_sum (fun i _ => price i))))

/-- The elementary sunflower comparisons in the order tgt, single2, upper2. -/
theorem sunflower_comparisons (M : MinProfile (Binary.s V) h x) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) :
    h p - rightBound (Binary.s V 1) ≤ 0 ∧
    -h p + (1-p)*x p ≤ 0 ∧
    h p + p*x p + rightBound (1-p) ≤ 0 := by
  have P := M.inequalities (Binary.bounds V)
  have he : leftBound p = -rightBound (1-p) := by rw [leftBound, rightBound, neg_div]
  have ht := M.minimum p hp 1 zero_lt_one
  simp [rightBound] at ht
  refine ⟨sub_nonpos.mpr ht, ?_, ?_⟩
  · linarith only [(P.complement p hp).2]
  · linarith only [(P.price p hp).2, he]

/-- The cmp and arm rows in the capset certificate. -/
theorem capset_comparisons (M : MinProfile (Binary.s V) h x) {p u m Γ : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (hu : 0 < u) (hm : 0 < m) (two : Binary.s V 2 ≤ Γ) :
    h p + p - rightBound Γ ≤ 0 ∧
    h p + p*rightBound u + (1-p)*rightBound m - rightBound (Binary.S V u m) ≤ 0 := by
  have l := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h₂ := M.minimum p hp 2 (by norm_num)
  rw [show rightBound 2 = 1 from div_self l.ne', mul_one] at h₂
  exact ⟨sub_nonpos.mpr (h₂.trans (div_le_div_of_nonneg_right
    (Real.log_le_log ((Binary.bounds V).pos (by norm_num)) two) l.le)),
    sub_nonpos.mpr (Binary.profile_lower V M hp hu hm)⟩

end Shannon.Six
