module

public import Shannon.ActiveExpectation

@[expose] public section

/-!
# The prescribed-row reduction

The selector at a vertex inspects only the upper space. Its two inputs
to the reduction are its marginal probability and a guaranteed fraction
of the original mass in expected value. The primary rows and the selector
are drawn independently, but every vertex uses the same draws.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s : Finset β} {w : β → ℝ}
  {V : Global T} {d : ℕ} {p v g : ℝ} {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop}

def Marginal (d : ℕ) (χ : γ → Space E → Prop) (p : ℝ) : Prop :=
  ∀ T : Space E, Module.finrank F T = d+1 → 𝔼 a, ind (χ a T) = p

def Valued (V : Global T) (d : ℕ) (χ : γ → Space E → Prop) (v : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System d G L s → (∀ i, 0 ≤ w i) →
      v * (∑ i ∈ s, w i) ≤ 𝔼 a, cost V G w (keep L s fun X => χ a X.2)

abbrev Bound (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (V : Global T) (d : ℕ) (v : ℝ) : Prop := Valued (E := E) V d hit v

def LocalValue (V : Global T) (G : Model β) (L : β → Flag E) (s : Finset β)
    (w : β → ℝ) (χ : γ → Space E → Prop) (v : ℝ) : Prop :=
  v * (∑ i ∈ s, w i) ≤ 𝔼 a, cost V G w (keep L s fun X => χ a X.2)

lemma high_average_of (h : System (d+1) G L s) (hg : ∀ a : Form E,
    LocalValue V G (fun i => cut a (L i)) (keep L s (fun X => hit a X.1)) w hit g) :
    (1-1/2^(d+1))*g*(∑ i ∈ s, w i) ≤ 𝔼 a, 𝔼 b, cost V G w (keep L s (High a b)) := by
  let t (a : Form E) := keep L s (fun X => hit a X.1)
  have mass : 𝔼 a, ∑ i ∈ t a, w i = (1-1/2^(d+1)) * (∑ i ∈ s, w i) :=
    mass_mean w L s (fun a X => hit a X.1) (fun _ hi => prob_hit (h.dims hi).2.1)
  rw [mul_comm _ g,mul_assoc,← mass,Finset.mul_expect]
  refine mean_le fun a => ?_
  refine (hg a).trans (mean_le fun b => cost_mono _ _ _ ?_)
  intro i hi
  obtain ⟨hi,hb⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2,hb⟩

lemma high_average (h : System (d+1) G L s) (hw : ∀ i, 0 ≤ w i) (hg : Bound E V d g) :
    (1-1/2^(d+1))*g*(∑ i ∈ s, w i) ≤ 𝔼 a, 𝔼 b, cost V G w (keep L s (High a b)) := by
  apply high_average_of h
  intro a
  exact hg (h.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw

omit [Nonempty γ] in
lemma low_average_of (h : System (d+1) G L s) (hv : ∀ a b : Form E,
    LocalValue V G (fun i => cut b (L i))
      (keep L s (fun X => ¬hit a X.2 ∧ hit b X.1)) w χ v) :
    ((1/2^(d+1))/2)*(1-1/2^(d+1))*v*(∑ i ∈ s, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, cost V G w (keep L s (Low a b (χ c))) := by
  let P (a b : Form E) (X : Flag E) := ¬hit a X.2 ∧ hit b X.1
  let t (a b : Form E) := keep L s (P a b)
  have mass : 𝔼 a, 𝔼 b, ∑ i ∈ t a b, w i =
      ((1/2^(d+1))/2)*(1-1/2^(d+1)) * (∑ i ∈ s, w i) := by
    have eq (a b : Form E) : (∑ i ∈ t a b, w i) = 𝔼 _c : Form E, ∑ i ∈ t a b, w i :=
      (Fintype.expect_const _).symm
    conv_lhs => enter [2, a, 2, b]; rw [eq]
    apply mass_three w L s (fun a b (_ : Form E) => P a b)
    intro i hi
    simp_rw [Fintype.expect_const,P,ind_and]
    rw [← Fintype.expect_mul_expect,prob_miss (h.dims hi).2.2,prob_hit (h.dims hi).2.1]
    rw [pow_succ _ (d+1),div_mul_eq_div_div]
  rw [mul_comm _ v,mul_assoc,← mass]
  simp_rw [Finset.mul_expect]
  refine mean_le fun a => mean_le fun b => ?_
  refine (hv a b).trans (mean_le fun c => cost_mono _ _ _ ?_)
  intro i hi
  obtain ⟨hi,hc⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1,(kept.mp hi).2.2,hc⟩

omit [Nonempty γ] in
lemma low_average (h : System (d+1) G L s) (hw : ∀ i, 0 ≤ w i) (hv : Valued V d χ v) :
    ((1/2^(d+1))/2)*(1-1/2^(d+1))*v*(∑ i ∈ s, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, cost V G w (keep L s (Low a b (χ c))) := by
  apply low_average_of h
  intro a b
  exact hv (h.after_cut b (subset _ _ _) (fun _ hi => (kept.mp hi).2.2)) hw

lemma arm_average (h : System (d+1) G L s) (hw : ∀ i, 0 ≤ w i)
    (hg : Bound E V d g) (hv : Valued V d χ v) :
    (∑ i ∈ s, w i) * ((1-1/2^(d+1))*(g+(1/2^(d+1))*v/2)) ≤
      𝔼 a, 𝔼 b, 𝔼 c, armPrice V G w L s a b (χ c) := by
  simp_rw [armPrice,Finset.expect_add_distrib,Fintype.expect_const]
  exact le_trans (by ring_nf; exact le_rfl) (add_le_add (high_average h hw hg) (low_average h hw hv))

omit [Nonempty γ] in
lemma center_average (h : System (d+1) G L s) (w : β → ℝ) (R : Prop → Prop)
    (hp : ∀ T : Space E, Module.finrank F T = d+1 → 𝔼 a, ind (R (χ a T)) = p) :
    𝔼 a, 𝔼 b, 𝔼 c, ∑ i ∈ keep L s (center a b (χ c) R), w i =
      p*(1/2^(d+1))^2/2 * (∑ i ∈ s, w i) := by
  apply mass_three w L s (fun a b c => center a b (χ c) R)
  intro i hi
  simp_rw [center,ind_and,← Finset.mul_expect, hp _ (h.dims hi).2.1,
    ← Finset.expect_mul,prob_core (h.dims hi)]
  ring


theorem reduce (hg : Bound E V d g) (hp : Marginal d χ p) (hv : Valued V d χ v) :
    let x : ℝ := 1 / 2^(d+1)
    let t := (1-x)*(g+x*v/2)
    Bound E V (d+1) (A V (p*x^2/2) t t + (1-p)*x^2/2) := by
  intro x t β G L s w h hw
  let m := ∑ i ∈ s, w i
  let W (a b : Form E) (c : γ) := weights V G w L s a b (χ c)
  let Q (a b : Form E) (c : γ) := ∑ i ∈ keep L s (center a b (χ c) Not), w i
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => hw i
  have hw' (i : Fin 3) : m * ![p*x^2/2,t,t] i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i := by
    fin_cases i
    · exact (mul_comm m (p*x^2/2)).trans_le (center_average h w id (χ := χ) hp).ge
    · exact arm_average h hw hg hv
    · rw [Finset.expect_comm]
      exact arm_average h hw hg hv
  have signedMean := three_means V signed W (fun a b c => weights_nonneg _ _ _ _ _ _ _ _ hw)
    (v := fun i => m * ![p*x^2/2,t,t] i) hw'
  rw [signed.scale V _ hm] at signedMean
  have hq : (1-p)*x^2/2 * m = 𝔼 a, 𝔼 b, 𝔼 c, Q a b c := by
    refine (center_average h w Not (χ := χ) ?_).symm
    intro T hT
    simp_rw [ind_not,Finset.expect_sub_distrib,Fintype.expect_const,hp T hT]
  rw [add_mul,mul_comm (A _ _ _ _),add_comm,hq]
  refine (add_le_add le_rfl signedMean).trans ?_
  simp_rw [← Finset.expect_add_distrib]
  let C (a : Form E) := cost V G w (keep L s (active a))
  have eq (a : Form E) : (𝔼 b, C (a+b)) = 𝔼 θ, C θ :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  have eq' : (𝔼 a, 𝔼 b, 𝔼 _c : γ, C (a+b)) = 𝔼 θ, C θ := by
    simp_rw [Fintype.expect_const,eq,Fintype.expect_const]
  refine le_trans ?_ eq'.le
  exact mean_le fun a => mean_le fun b => mean_le fun c => value V a b (χ c) h hw

end Shannon.Layer.Active
