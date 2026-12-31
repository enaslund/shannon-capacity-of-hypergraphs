module

public import Shannon.MarkedAverage

@[expose] public section

/-!
# A common lower price for flags and marks

The marked contribution has center to arm ratio at least that of
the flags. Thus it pays the common rate on the center in addition
to the entire recursive credit on the arms.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u r : Finset β} {w : β → ℝ}
  {V : Global cap} {d : ℕ} {o : Option ℕ}
  {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop} {p v g : ℝ}


lemma ray_profit (V : Global cap) {x t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1) (ht : x/4 ≤ t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let j := a*(p*x^2/2)+b*(2*x*(1-x))
    let k := a*t+b*((1-x)*(1-2*x)*rate V)
    a*A V (p*x^2/2) t t + b*((1-x)*rate V) ≤ A V j k k := by
  have hx₁ : 0 < 1-x := by linarith
  have hx₂ : 0 ≤ 1-2*x := by linarith
  have hr : 0 ≤ rate V := (by norm_num : (0:ℝ) ≤ 1/4).trans (rate_lower V)
  have ht' : 0 < t := by linarith
  have h : p*x^2/2*((1-x)*(1-2*x)*rate V) ≤ t*(2*x*(1-x)) := by
    calc
      _ ≤ 1*x^2/2*((1-x)*1*1) := by
        gcongr
        · linarith
        · exact rate_le V
      _ = x/4*(2*x*(1-x)) := by ring
      _ ≤ _ := by gcongr
  have e := signed_increment V (by positivity) ht' ha hb (by positivity) (by positivity) h
  rw [show rate V*(2*x*(1-x)) + (1-x)*(1-2*x)*rate V = (1-x)*rate V by ring] at e
  exact e

theorem MarkBound.reduce (hg : MarkBound E o V d g) (hp : Marginal d χ p)
    (hv : LowValue o V d χ v) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (ht : (1/2^(d+1))/4 ≤ (1-1/2^(d+1))*(g+(1/2^(d+1))*v/2)) :
    let x : ℝ := 1/2^(d+1)
    let t := (1-x)*(g+x*v/2)
    MarkBound E o V (d+1) (A V (p*x^2/2) t t + (1-p)*x^2/2) := by
  intro x t β G L s m w h chart hw
  let n := ∑ i ∈ s, w i
  let l := ∑ i ∈ m, w i
  let j := n*(p*x^2/2)+l*(2*x*(1-x))
  let k := n*t+l*((1-x)*(1-2*x)*rate V)
  let W (a b : Form E) (c : γ) := markedPrices V G w L s m a b (χ c)
  let Q (a b : Form E) (c : γ) := ∑ i ∈ keep L s (center a b (χ c) Not), w i
  have hn : 0 ≤ n := Finset.sum_nonneg fun i _ => hw i
  have hl : 0 ≤ l := Finset.sum_nonneg fun i _ => hw i
  have hw' (i : Fin 3) : ![j,k,k] i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i := by
    fin_cases i
    · change j ≤ 𝔼 a, 𝔼 b, 𝔼 c, ((∑ i ∈ keep L s (center a b (χ c) id), w i) +
          (∑ i ∈ keep L m (Ray a b), w i))
      simp_rw [Finset.expect_add_distrib]
      rw [center_average h.flags w id (χ := χ) hp,h.ray_average w]
      unfold j x n l
      exact le_of_eq (by ring)
    · exact h.arm_average chart hw hg hv
    · rw [Finset.expect_comm]
      exact h.arm_average chart hw hg hv
  have signedMean := three_means V signed W (fun a b c =>
    markedPrices_nonneg _ _ _ _ _ _ _ _ _ hw) hw'
  have hq : (1-p)*x^2/2 * n = 𝔼 a, 𝔼 b, 𝔼 c, Q a b c := by
    refine (center_average h.flags w Not (χ := χ) ?_).symm
    intro T hT
    simp_rw [ind_not,Finset.expect_sub_distrib,Fintype.expect_const,hp T hT]
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/2 := by
    unfold x
    gcongr
    exact le_self_pow₀ (by norm_num) (by omega)
  have profit := ray_profit V hx hx' hp₀ hp₁ ht hn hl
  refine le_trans (b := (1-p)*x^2/2*n + A V j k k) ?_ ?_
  · change _ * n + rate V * (1-x) * l ≤ _
    change _ ≤ A V j k k at profit
    linarith only [profit]
  refine (add_le_add hq.le signedMean).trans ?_
  simp_rw [← Finset.expect_add_distrib]
  let C (a : Form E) := cost V G w (selected L s m a)
  have eq (a : Form E) : (𝔼 b, C (a+b)) = 𝔼 θ, C θ :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  have eq' : (𝔼 a, 𝔼 b, 𝔼 _c : γ, C (a+b)) = 𝔼 θ, C θ := by
    simp_rw [Fintype.expect_const,eq,Fintype.expect_const]
  refine le_trans ?_ eq'.le
  exact mean_le fun a => mean_le fun b => mean_le fun c => h.value V a b (χ c) hw

end Shannon.Layer.Active
