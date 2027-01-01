module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Shannon.Weights

@[expose] public section

/-!
# Supporting functionals for a homogeneous price

For a probability vector p, maximize ∏ᵢ xᵢ ^ pᵢ on the nonnegative
unit ball of P. Only indices with pᵢ > 0 matter. At a maximizer x,
move toward y along (x + t y) / (1 + t P(y)), which stays in the ball.
The right derivative of the logarithm of the product is nonpositive,
so ∑ᵢ pᵢ yᵢ / xᵢ ≤ P(y). The factor 1/2 in the lower bound also covers
a pair of letters sharing a single weight.
-/
noncomputable section
namespace Shannon
open Set Filter Topology

variable {ι : Type} [Fintype ι]

structure ContactLaws (P : (ι → ℝ) → ℝ) : Prop where
  lower : ∀ x, (∀ i, 0 ≤ x i) → ∀ i, x i / 2 ≤ P x
  upper : ∀ x, (∀ i, 0 ≤ x i) → P x ≤ ∑ i, x i
  mix : ∀ w u v a b, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ a → 0 ≤ b →
    (∀ i, w i ≤ a * u i + b * v i) → P w ≤ a * P u + b * P v

/-- Every finite alphabet has the contact inequalities for a simultaneous valuation. -/
theorem Tensor.Model.contactLaws [Nonempty ι] (M : Tensor.Model ι)
    {T : Tensor.Graph} (V : Tensor.Global T) : ContactLaws (M.price V) where
  lower _ hx i := (half_le_self (hx i)).trans (M.lower V _ _)
  upper _ := M.upper V
  mix _ _ _ _ _ hu hv ha hb h := M.mix V hu hv ha hb h

/-- A point x where P and the linear functional with coefficients pᵢ/xᵢ both take value 1. -/
structure Contact (P : (ι → ℝ) → ℝ) (p x : ι → ℝ) : Prop where
  le : ∀ i, p i ≤ x i
  upper : ∀ i, x i ≤ 2
  zero : ∀ i, p i = 0 → x i = 0
  unit : P x = 1
  support : ∀ y, (∀ i, 0 ≤ y i) → (∑ i, p i * y i / x i) ≤ P y

variable {P : (ι → ℝ) → ℝ} {p : ι → ℝ}
namespace ContactLaws

private def ball (P : (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ P x ≤ 1}

/-- The simplex and monotonicity give compactness even without assuming
any regularity at the boundary of the orthant. -/
private lemma compact (L : ContactLaws P) : IsCompact (ball P) := by
  let C : Set (ι → ℝ) :=
    ⋂ y : ι → ℝ, {x | P y ≤ 1 + ∑ i, |y i - x i|}
  have hc : IsClosed C := by
    apply isClosed_iInter
    intro y
    apply isClosed_le continuous_const
    fun_prop
  have he : ball P = Icc (0 : ι → ℝ) (fun _ => 2) ∩ C := by
    ext x
    constructor
    · rintro ⟨hx, hP⟩
      refine ⟨⟨hx, fun i => ?_⟩, mem_iInter.mpr fun y => ?_⟩
      · change x i ≤ 2
        linarith [L.lower x hx i]
      · let z := fun i => |y i - x i|
        have hz (i) : 0 ≤ z i := abs_nonneg _
        have h := L.mix y x z 1 1 hx hz (by norm_num) (by norm_num)
          (by intro i; dsimp [z]; linarith [le_abs_self (y i - x i)])
        change P y ≤ 1 + ∑ i, z i
        linarith [L.upper z hz]
    · rintro ⟨⟨hx, _⟩, hr⟩
      have h : P x ≤ 1 + ∑ i, |x i - x i| := mem_iInter.mp hr x
      exact ⟨hx, by simpa using h⟩
  rw [he]
  exact isCompact_Icc.inter_right hc

private lemma supporting (L : ContactLaws P) (s : Finset ι) (hs : ∑ i ∈ s, p i = 1)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hpx : P x ≤ 1)
    (hpos : ∀ i ∈ s, 0 < x i)
    (hm : ∀ z ∈ ball P, (∏ i ∈ s, z i ^ p i) ≤ ∏ i ∈ s, x i ^ p i)
    (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (∑ i ∈ s, p i * y i / x i) ≤ P y := by
  have hne : s.Nonempty := by
    by_contra! h
    simp [h] at hs
  obtain ⟨j, _⟩ := hne
  have hn := (div_nonneg (hy j) (by norm_num : (0 : ℝ) ≤ 2)).trans (L.lower y hy j)
  let z (t : ℝ) (i : ι) := (x i + t * y i) / (1 + t * P y)
  let f (t : ℝ) := ∑ i ∈ s, p i * Real.log (z t i)
  have hlog (u : ι → ℝ) (hu : ∀ i ∈ s, 0 < u i) :
      Real.log (∏ i ∈ s, u i ^ p i) = ∑ i ∈ s, p i * Real.log (u i) := by
    rw [Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hu i hi) (p i)).ne')]
    exact Finset.sum_congr rfl fun i hi => Real.log_rpow (hu i hi) _
  have hm' (t : ℝ) (ht : 0 < t) : f t ≤ f 0 := by
    have hd : 0 < 1 + t * P y := by positivity
    have hz (i) (hi : i ∈ s) : 0 < z t i :=
      div_pos (add_pos_of_pos_of_nonneg (hpos i hi) (mul_nonneg ht.le (hy i))) hd
    have hb : z t ∈ ball P := by
      refine ⟨fun i => div_nonneg (add_nonneg (hx i) (mul_nonneg ht.le (hy i))) hd.le, ?_⟩
      apply (L.mix _ x y (1 / (1 + t * P y)) (t / (1 + t * P y)) hx hy
        (by positivity) (by positivity) ?_).trans
      · field_simp
        linarith
      · intro i
        dsimp [z]
        field_simp
        ring_nf
        exact le_rfl
    have h := Real.log_le_log (Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (hz i hi) _)
      (hm _ hb)
    rw [hlog _ hz, hlog _ hpos] at h
    simpa [f, z] using h
  have hd : HasDerivAt f (∑ i ∈ s, p i * ((y i - x i * P y) / x i)) 0 := by
    unfold f
    apply HasDerivAt.fun_sum
    intro i hi
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const (y i)).const_add (x i)).div
      (((hasDerivAt_id' (0 : ℝ)).mul_const (P y)).const_add 1) (by norm_num)
    simpa [z] using (hd.log (by simpa using (hpos i hi).ne')).const_mul (p i)
  have hd' : (∑ i ∈ s, p i * ((y i - x i * P y) / x i)) ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      hd.hasDerivWithinAt)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm' r hr.1)) hr.1.le
  apply sub_nonpos.mp
  apply le_trans _ hd'
  conv_lhs => rhs; rw [← one_mul (P y), ← hs, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [(hpos i hi).ne']

/-- Normalized supporting point for any probability vector, including boundary faces. -/
theorem exists_contact (L : ContactLaws P) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ x, Contact P p x := by
  classical
  let s := Finset.univ.filter fun i => 0 < p i
  have he (i) (hi : i ∈ s) : 0 < p i := (Finset.mem_filter.mp hi).2
  have hs' : ∑ i ∈ s, p i = 1 :=
    (Finset.sum_filter_of_ne (fun i _ hi => (hp i).lt_of_ne (Ne.symm hi))).trans hs
  let F (z : ι → ℝ) := ∏ i ∈ s, z i ^ p i
  have hF : Continuous F := by
    unfold F
    apply continuous_finsetProd
    intro i _
    exact (continuous_apply i).rpow_const fun _ => Or.inr (hp i)
  have hb : p ∈ ball P := ⟨hp, (L.upper _ hp).trans hs.le⟩
  obtain ⟨u, ⟨hu, hu'⟩, hm⟩ := L.compact.exists_isMaxOn ⟨p, hb⟩ hF.continuousOn
  have hf : 0 < F u :=
    lt_of_lt_of_le (Finset.prod_pos (fun i hi => Real.rpow_pos_of_pos (he i hi) _)) (hm hb)
  let x (i : ι) := if 0 < p i then u i else 0
  have hz (i) (hi : p i = 0) : x i = 0 := by simp [x, hi]
  have hx (i) : 0 ≤ x i := by unfold x; split <;> simp [hu]
  have hpos (i) (hi : i ∈ s) : 0 < x i := by
    simp [x, he i hi]
    refine (hu i).lt_of_ne (fun h => hf.ne' ?_)
    exact Finset.prod_eq_zero hi (by rw [← h, Real.zero_rpow (he i hi).ne'])
  have hpx : P x ≤ 1 := by
    refine (L.mix x u u 1 0 hu hu zero_le_one (le_refl _) ?_).trans ?_
    · intro i
      simp only [x, one_mul, zero_mul, add_zero]
      split <;> simp [hu]
    · simpa using hu'
  have hsup (y) (hy : ∀ i, 0 ≤ y i) : (∑ i, p i * y i / x i) ≤ P y := by
    have h := L.supporting s hs' x hx hpx hpos (fun z h => (hm h).trans_eq
      (Finset.prod_congr rfl (fun i hi => by simp [x, he i hi]))) y hy
    rwa [Finset.sum_filter_of_ne (by
      intro i _ hi
      exact (hp i).lt_of_ne fun hh => hi (by simp [← hh]))] at h
  refine ⟨x, ?_, ?_, hz, le_antisymm hpx ?_, hsup⟩
  · intro i
    rcases (hp i).eq_or_lt with heq|hi
    · exact heq.symm.le.trans (hx i)
    have hx' := hpos i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    let e (j : ι) : ℝ := if j = i then 1 else 0
    have hne (j) : 0 ≤ e j := by unfold e; split <;> norm_num
    have h : p i / x i ≤ 1 := by
      simpa [e, mul_ite, ite_div] using (hsup e hne).trans (L.upper e hne)
    simpa using (div_le_iff₀ hx').mp h
  · intro i
    linarith [L.lower x hx i]
  · refine le_trans ?_ (hsup _ hx)
    rw [← hs]
    apply Finset.sum_le_sum
    intro i _
    rcases (hp i).eq_or_lt with h|h
    · simp [← h]
    · have ht := hpos i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [mul_div_cancel_right₀ _ ht.ne']

end ContactLaws
end Shannon
