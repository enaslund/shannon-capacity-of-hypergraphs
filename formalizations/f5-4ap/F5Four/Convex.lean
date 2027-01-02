module

public import F5Four.Score

/-!
# A three-point certificate

All terms in the score are positive combinations of exponentials.
Each secant gives lower bounds outside its own interval.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset Real

/-- Convexity after multiplication by an arbitrary exponential. -/
private def Curve (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ => f p * x^p)

/-- This formulation makes closure under products immediate. -/
private def Mix (f : ℝ → ℝ) : Prop :=
  ∀ g, Curve g → Curve fun p => f p * g p

namespace Mix

variable {f g : ℝ → ℝ} {ι : Type}

private lemma const {a : ℝ} (h : 0 ≤ a) : Mix (fun _ => a) := by
  intro g z x hx
  simpa only [smul_eq_mul, mul_assoc] using (z x hx).smul h

private lemma pow {a : ℝ} (h : 0 ≤ a) : Mix (fun p => a^p) := by
  intro g z x hx
  exact (z _ (mul_nonneg h hx)).congr (fun p _ => by simp only [Real.mul_rpow h hx]; ring)

private lemma add (u : Mix f) (v : Mix g) : Mix (fun p => f p + g p) := by
  intro h z x hx
  exact ((u h z x hx).add (v h z x hx)).congr fun p _ => by simp only [Pi.add_apply, add_mul]

private lemma mul (u : Mix f) (v : Mix g) : Mix (fun p => f p * g p) := by
  intro h z
  simpa only [mul_assoc] using u _ (v h z)

private lemma div (u : Mix f) {c : ℝ} (v : 0 ≤ c) : Mix (fun p => f p / c) := by
  simpa only [div_eq_mul_inv] using u.mul (const (inv_nonneg.mpr v))

private lemma sum (s : Finset ι) (F : ι → ℝ → ℝ) (h : ∀ i, Mix (F i)) :
    Mix (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using const (le_refl (0 : ℝ))
  | @insert a s ha ih => simp only [sum_insert ha]; exact (h a).add ih

private lemma prod [Fintype ι] (F : ι → ℝ → ℝ) (h : ∀ i, Mix (F i)) :
    Mix (fun p => ∏ i, F i p) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [prod_empty] using const (zero_le_one' ℝ)
  | @insert a s ha ih => simp only [prod_insert ha]; exact (h a).mul ih

private lemma average [Fintype ι] (F : ι → ℝ → ℝ) (h : ∀ i, Mix (F i)) :
    Mix (fun p => avg fun i => F i p) := (sum univ F h).div (Nat.cast_nonneg _)

private lemma spread_mix (R : Tags) : Mix fun p => spread p R := by
  apply prod
  intro i
  apply average
  exact fun _ => pow (eta_nn _ _ _ _)

private lemma branches (b : F) (i : Site) : Mix fun p => branch p b i := by
  have basic (R : Tags) : Mix (fun p => solo p b R) := by
    unfold solo
    split
    · exact (pow (shiftRate_nn _)).mul (spread_mix _)
    exact const le_rfl
  have shared (j : Site) (R : Tags) : Mix (fun p => twin p b i j R) := by
    unfold twin
    split
    · refine ((div (pow (mul_nonneg (by positivity) (addRate_nn _ _)))
        (mul_nonneg (by positivity) (by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) (loc R b).card]))).mul ?_).mul (spread_mix _)
      apply average
      intro u
      apply average
      intro v
      exact pow (add_nonneg (eta_nn _ _ _ _) (eta_nn _ _ _ _))
    exact const le_rfl
  have marked (R : Tags) : Mix (fun p => own p b i R) := by
    unfold own
    split
    · refine mul ?_ (spread_mix _)
      apply average
      intro v
      apply pow
      exact add_nonneg (mul_nonneg (addRate_nn _ _) (eta_nn _ _ _ _))
        (mul_nonneg (ite_nonneg (addRate_nn _ _) le_rfl) (eta_nn _ _ _ _))
    exact const le_rfl
  unfold branch
  refine add (add (sum _ _ basic) ?_) (add (add (sum _ _ marked) ?_) ?_)
  · apply sum; exact fun j => sum _ _ (shared j)
  · apply average; exact fun _ => pow (add_nonneg (eta_nn _ _ _ _) (eta_nn _ _ _ _))
  apply average; exact fun _ => pow (eta_nn _ _ _ _)

private lemma convex (h : Mix f) : ConvexOn ℝ (Set.Ioi 0) f := by
  have t : Curve (fun _ => 1) := by
    intro x hx
    simp only [one_mul]
    rcases hx.eq_or_lt with rfl|hx
    · exact (convexOn_const 0 (convex_Ioi _)).congr fun p hp =>
        (Real.zero_rpow (show (0 : ℝ) < p from hp).ne').symm
    have g := convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (Real.log x))
    exact (g.subset (fun _ _ => Set.mem_univ _) (convex_Ioi _)).congr fun p _ =>
      (Real.rpow_def_of_pos hx p).symm
  simpa only [one_rpow, mul_one] using h _ t 1 zero_le_one

end Mix

theorem score_convex : ConvexOn ℝ (Set.Ioi 0) score := by
  apply Mix.convex
  unfold score
  apply Mix.mul (Mix.pow (div_nonneg (by norm_num) budget_pos.le))
  apply Mix.sum
  intro b
  exact Mix.sum _ _ (Mix.branches b)

theorem by_secants
    (left : 97.4855 ≤ score (43/56) ∧ score (43/56) ≤ 97.4857)
    (mid : 97.4851 ≤ score (10/13) ∧ score (10/13) ≤ 97.4853)
    (right : 97.4858 ≤ score (47/61) ∧ score (47/61) ≤ 97.4860)
    (p : ℝ) (hp : 0 < p) : 97.484 < score p := by
  obtain ⟨a, a'⟩ := left
  obtain ⟨b, b'⟩ := mid
  obtain ⟨c, c'⟩ := right
  have l : (score (10/13) - score (43/56)) / (10/13 - 43/56) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [b', a]) (by norm_num)
  have r : 0 ≤ (score (47/61) - score (10/13)) / (47/61 - 10/13) :=
    div_nonneg (by linarith only [c, b']) (by norm_num)
  rcases lt_or_ge p (43/56) with q|q
  · have g := score_convex.slope_mono_adjacent hp (by norm_num : (10/13 : ℝ) ∈ Set.Ioi 0)
      q (by norm_num)
    have h := (div_le_iff₀ (sub_pos.mpr q)).mp (g.trans l)
    linarith only [h, a]
  rcases lt_or_ge (47/61) p with t|t
  · have g := score_convex.slope_mono_adjacent (by norm_num : (10/13 : ℝ) ∈ Set.Ioi 0)
      hp (by norm_num) t
    have h := (le_div_iff₀ (sub_pos.mpr t)).mp (r.trans g)
    linarith only [h, c]
  rcases lt_trichotomy p (10/13) with u|rfl|u
  · have g := score_convex.slope_mono_adjacent hp (by norm_num : (47/61 : ℝ) ∈ Set.Ioi 0)
      u (by norm_num)
    have h : (score (47/61) - score (10/13)) / (47/61 - 10/13) ≤ 0.75 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 47/61 - 10/13)]
      linarith only [b, c']
    have z := (div_le_iff₀ (sub_pos.mpr u)).mp (g.trans h)
    linarith only [b, z, q]
  · linarith only [b]
  have g := score_convex.slope_mono_adjacent (by norm_num : (43/56 : ℝ) ∈ Set.Ioi 0)
    hp (by norm_num) u
  have h : (-0.5 : ℝ) ≤ (score (10/13) - score (43/56)) / (10/13 - 43/56) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10/13 - 43/56)]
    linarith only [a', b]
  have z := (le_div_iff₀ (sub_pos.mpr u)).mp (h.trans g)
  linarith only [b, z, t]

end Shannon.Four
