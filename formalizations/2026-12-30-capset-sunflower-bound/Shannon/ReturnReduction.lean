module

public import Shannon.ReturnAverage

@[expose] public section

/-!
# The common center price and a bonus in both arms
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {x : β → Prop} {f : β → E} {r : Form E} {c q v p l : ℝ}
    {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop}


private lemma improved (V : Global cap) {x t e : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1) (ht : x/4 ≤ t)
    {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (he : p*x^2/2 ≤ e*t) :
    let j := a*(p*x^2/2)+b*(2*x*(1-x))
    let k := a*t+b*((1-x)*(1-2*x)*rate V)+z
    a*A V (p*x^2/2) t t + b*((1-x)*rate V) + (1-e*(1-rate V))*z ≤ A V j k k := by
  intro j k
  let u := p*x^2/2
  have hu : 0 < u := by unfold u; positivity
  have hr : 0 ≤ rate V := (by norm_num : (0:ℝ) ≤ 1/4).trans (rate_lower V)
  have hx₁ : 0 < 1-x := by linarith
  have hx₂ : 0 ≤ 1-2*x := by linarith
  have ht' : 0 < t := by linarith
  have hj : 0 ≤ j := by unfold j; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  let w := z/t
  have hw : 0 ≤ w := by unfold w; positivity
  have e₀ : w*t = z := div_mul_cancel₀ _ ht'.ne'
  have l := ray_profit V hx hx' hp hp' ht (add_nonneg ha hw) hb
  have h₁ : A V 1 0 0 ≤ 1 := by
    have h := signed.upper V (w := ![1,0,0]) (by intro i; fin_cases i <;> norm_num)
    simpa [A,Fin.sum_univ_succ] using h
  have h₂ : (a+w)*A V u t t + b*((1-x)*rate V) ≤ 1*A V j k k + (w*u)*A V 1 0 0 := by
    refine l.trans ?_
    rw [A,A,A]
    refine signed.mix V (by intro i; fin_cases i <;> simp [hj,hk])
      (by intro i; fin_cases i <;> norm_num) zero_le_one (mul_nonneg hw hu.le) ?_
    intro i
    fin_cases i <;> simp <;> (first | unfold j u | unfold k) <;> linarith only [e₀]
  change u ≤ e*t at he
  have z₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hw)
    (sub_nonneg.mpr (rate_le V))
  rw [mul_left_comm w e,e₀] at z₁
  change a*A V u t t + _ + _ ≤ _
  linarith only [h₂,e₀,z₁,mul_le_mul_of_nonneg_left (rate_line V hu ht') hw,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hw hu.le)]

theorem Bound.reduce (hg : Bound E n V d g l) (hl : 0 ≤ l) {e : ℝ}
    (he : p*(1/2^(d+1))^2/2 ≤ e*((1-1/2^(d+1))*(g+(1/2^(d+1))*v/2))) (hp : Marginal d χ p)
    (hv : LowValue (some n) V d χ v) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (ht : (1/2^(d+1))/4 ≤ (1-1/2^(d+1))*(g+(1/2^(d+1))*v/2)) :
    let x : ℝ := 1/2^(d+1)
    let t := (1-x)*(g+x*v/2)
    Bound E n V (d+1) (A V (p*x^2/2) t t + (1-p)*x^2/2) ((1-e*(1-rate V))*((1-x)*l)) := by
  intro x t β G L s m u X f r w h chart hw
  let n := ∑ i ∈ s, w i
  let Lm := ∑ i ∈ m, w i
  let j := n*(p*x^2/2)+Lm*(2*x*(1-x))
  let extra := (1-x)*l*(∑ i ∈ u, w i)
  let k := n*t+Lm*((1-x)*(1-2*x)*rate V)+extra
  let W (a b : Form E) (c : γ) := prices V G w L s m u r a b (χ c)
  let Q (a b : Form E) (c : γ) := ∑ i ∈ keep L s (center a b (χ c) Not), w i
  have hn : 0 ≤ n := Finset.sum_nonneg fun i _ => hw i
  have hlm : 0 ≤ Lm := Finset.sum_nonneg fun i _ => hw i
  have hw' (i : Fin 3) : ![j,k,k] i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i := by
    fin_cases i
    · change j ≤ 𝔼 a, 𝔼 b, 𝔼 c, ((∑ i ∈ keep L s (center a b (χ c) id), w i) +
          (∑ i ∈ keep L m (Ray a b), w i))
      simp_rw [Finset.expect_add_distrib]
      rw [center_average h.base.flags w id (χ := χ) hp,h.base.ray_average w]
      unfold j x n Lm
      exact le_of_eq (by ring)
    · exact h.rise_mean chart hw hg hv
    · rw [Finset.expect_comm]
      exact h.rise_mean chart hw hg hv
  have signedMean := three_means V signed W (fun a b c =>
    prices_nonneg V r _ _ _ G L s m u hw) hw'
  have hq : (1-p)*x^2/2 * n = 𝔼 a, 𝔼 b, 𝔼 c, Q a b c := by
    refine (center_average h.base.flags w Not (χ := χ) ?_).symm
    intro T hT
    simp_rw [ind_not,Finset.expect_sub_distrib,Fintype.expect_const,hp T hT]
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/2 := by
    unfold x
    gcongr
    exact le_self_pow₀ (by norm_num) (by omega)
  have hd : 0 ≤ extra := mul_nonneg (mul_nonneg (by linarith) hl) (Finset.sum_nonneg fun _ _ => hw _)
  have profit := improved V hx hx' hp₀ hp₁ ht hn hlm hd he
  refine le_trans (b := (1-p)*x^2/2*n + A V j k k) ?_ ?_
  · change _ * n + rate V * (1-x) * Lm + (1-e*(1-rate V))*((1-x)*l)*(∑ i ∈ u, w i) ≤ _
    change _ ≤ A V j k k at profit
    unfold extra at profit
    linarith only [profit]
  refine (add_le_add hq.le signedMean).trans ?_
  simp_rw [← Finset.expect_add_distrib]
  let C (a : Form E) := cost V G w (total L s m u a)
  have eq (a : Form E) : (𝔼 b, C (a+b)) = 𝔼 θ, C θ :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  have eq' : (𝔼 a, 𝔼 b, 𝔼 _c : γ, C (a+b)) = 𝔼 θ, C θ := by
    simp_rw [Fintype.expect_const,eq,Fintype.expect_const]
  refine le_trans ?_ eq'.le
  exact mean_le fun a => mean_le fun b => mean_le fun c => h.value V r a b (χ c) hw


end Shannon.Layer.Active.Return
