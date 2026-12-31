module

public import Shannon.ActiveBase

@[expose] public section

/-!
# Passing a finite row bound to every larger dimension

The product of survival factors can be avoided. Continue the ordinary
recursion using only the universal signed estimate A(a,t,t) ≥ t+a/2.
The discounted lower bound then persists at every larger dimension.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {V : Global T} {d : ℕ} {v η : ℝ}

lemma Valued.unrestricted {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop}
    (h : Valued V d χ v) {β : Type} {G : Model β} {L : β → Flag E} {s : Finset β}
    {w : β → ℝ} (hs : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    v * (∑ i ∈ s, w i) ≤ cost V G w s := by
  apply (h hs hw).trans
  exact le_trans (mean_le fun a => cost_mono V G w
    (subset L s (fun X => χ a X.2))) (Fintype.expect_const _).le

lemma Valued.weaken {γ : Type} [Fintype γ] {χ : γ → Space E → Prop}
    (h : Valued V d χ v) (he : η ≤ v) : Valued V d χ η := by
  intro β G L s w hs hw
  exact (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun i _ => hw i)).trans (h hs hw)

lemma signed_half (V : Global T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b + a/2 ≤ A V a b b := by
  have L := endpointLaws V
  have hl := L.slope_lower
  rw [add_comm]
  refine le_trans (add_le_add_left ?_ b) (L.signed_estimate _ _ ha hb)
  exact div_le_div_of_nonneg_left ha (by linarith) (by linarith [L.slope_upper])

private lemma extend_eta (V : Global T) {x g : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) (he : η ≤ 1/2) (h : η ≤ (1-x)*g) (hg : 0 ≤ g) :
    let t := (1-x)*(1+x/2)*g
    η ≤ (1-x/2)*(A V ((1-x)*x^2/2) t t + x^3/2) := by
  intro t
  have hx₁ : 0 ≤ 1-x := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have hmul : 0 ≤ 1-x/2 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add_left (signed_half V (by positivity) ht) (x^3/2)) hmul)
  have e : (1-x/2)*t = (1-x^2/4)*((1-x)*g) := by unfold t; ring
  have c : 0 ≤ 1-x^2/4 := by nlinarith
  have r : 1/2 ≤ (1-x/2)*(1-x) := by nlinarith
  have q := mul_le_mul_of_nonneg_right r (sq_nonneg x)
  have u := mul_le_mul_of_nonneg_right he (sq_nonneg x)
  have p := mul_nonneg hmul (show 0 ≤ x^3 by positivity)
  nlinarith only [q,u,p,e,mul_le_mul_of_nonneg_left h c]

theorem persistent (h : Bound E V d v) (hd : 1 ≤ d)
    (he : 0 ≤ η) (he' : η ≤ 1/2) (hle : η ≤ (1-1/2^(d+1))*v) (r : ℕ) :
    ∃ g, Bound E V (r+d) g ∧ η ≤ (1-1/2^(r+d+1))*g := by
  induction r with
  | zero => simpa using (show ∃ g, Bound E V d g ∧ η ≤ (1-1/2^(d+1))*g from ⟨v,h,hle⟩)
  | succ r ih =>
    obtain ⟨g,hg,e⟩ := ih
    let x : ℝ := 1/2^(r+d+1)
    have hx : 0 ≤ x := by unfold x; positivity
    have hx' : x ≤ 1/4 := by
      unfold x
      apply one_div_le_one_div_of_le (by norm_num)
      exact (show (4:ℝ) = 2^2 by norm_num).le.trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hgn : 0 ≤ g := nonneg_of_mul_nonneg_right (he.trans e) (by change 0 < 1-x; linarith)
    rw [Nat.succ_add]
    refine ⟨_,ordinary hg,?_⟩
    have t := extend_eta V hx hx' he' e hgn
    rwa [show (1:ℝ)/2^((r+d).succ+1) = x/2 by
      unfold x; rw [Nat.succ_eq_add_one,pow_succ _ (r+d+1),div_mul_eq_div_div]]

theorem persist (h : Bound E V d v) (hd : 1 ≤ d)
    (he : 0 ≤ η) (he' : η ≤ 1/2) (hle : η ≤ (1-1/2^(d+1))*v) (r : ℕ) :
    Bound E V (r+d) η := by
  obtain ⟨g,hg,e⟩ := persistent h hd he he' hle r
  have hp : (0:ℝ) < 1-1/2^(r+d+1) := by
    rw [sub_pos]
    exact (div_lt_self (by norm_num) (one_lt_pow₀ (by norm_num) (by omega)))
  have hgn := nonneg_of_mul_nonneg_right (he.trans e) hp
  exact Valued.weaken hg (e.trans (mul_le_of_le_one_left hgn (by simp)))

end Shannon.Layer.Active
