module

public import Corners.Coding.Rotate

/-! # The weighted two-stage capacity bound -/

public section
noncomputable section
namespace Corners.Coding
open Finset

variable {p : ℕ} [NeZero p] {A J K L : Type} [Fintype A] [Fintype K] [Nonempty K]
    [Fintype J] [Fintype L]
    {X : Axis → A → K → ZMod p} {Y : Axis → A → J → ℤ} {Z : Axis → A → L → ℤ}
    {w v : Axis → A → ℝ}

lemma type_bound (hx : Balanced X) (hy : Balanced Y) (hz : Balanced Z)
    (hi : Function.Injective (triple Z))
    (hw : ∀ l, Cost (X l) (Y l) (w l)) (hv : ∀ l, Cost (context X Y l) (Z l) (v l))
    {n : ℕ} (hn : 0 < n) {s : Finset (Fin n → A)} (u : ↥s)
    (h : ∀ i : ↥s, hist i.val = hist u.val) :
    (s.card:ℝ)^3 * (mass w u.val * mass v u.val)^2 ≤
      1152^2 * (theta p ^ Fintype.card K)^(3*n) := by
  have hp := theta_pos p
  have nn : 0 ≤ (1152:ℝ)^2 * (theta p ^ Fintype.card K)^(3*n) := by positivity
  rcases (mass_nn (fun l => (hw l).1) u.val).eq_or_lt with e|ha
  · rw [← e,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero]; exact nn
  rcases (mass_nn (fun l => (hv l).1) u.val).eq_or_lt with e|hb
  · rw [← e,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]; exact nn
  have : Nonempty ↥s := ⟨u⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have c := pack (hx.rotate s) (hy.rotate s) (hz.rotate s) (rotate_energy Y u h)
    (rotate_energy Z u h) (rotate_inj hi) ha hb
    (fun l => rotate_cost Y hw u h l _ (by
      intro i j he r t
      exact funext fun k => congrFun he ((r,t),k)))
    (fun l => rotate_cost Z hv u h l _ (by
      intro i j he r t
      refine Prod.ext (funext fun k => congrFun (congrArg Prod.fst he) ((r,t),k)) ?_
      funext a z
      have e := congrFun (congrFun (congrArg Prod.snd he) (a-r)) ((r,t),z)
      simpa only [context,triple,rotate,sub_add_cancel] using e))
  rw [← pow_mul,mul_comm (Fintype.card K)]
  simpa only [Batch,Slots,Axis,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    Nat.cast_pow,Fintype.card_prod] using c

/-- A gain cubed equals the square of the six trial probabilities multiplied together.
This form is convenient even when some of the probabilities vanish. -/
theorem weighted_bound (hx : Balanced X) (hy : Balanced Y) (hz : Balanced Z)
    (hi : Function.Injective (triple Z))
    (hw : ∀ l, Cost (X l) (Y l) (w l)) (hv : ∀ l, Cost (context X Y l) (Z l) (v l))
    {g : A → ℝ} (hg : ∀ i, g i ^ 3 = (∏ l, w l i * v l i)^2) :
    ∑ i, g i ≤ theta p ^ Fintype.card K := by
  have hp := theta_pos p
  rcases le_or_gt (∑ i, g i) 0 with h|h
  · exact h.trans (by positivity)
  apply le_of_pow_le_pow_left₀ (show 3 ≠ 0 by decide) (by positivity)
  apply drop_polynomial (by positivity) (3*Fintype.card A) (C := 1152^2)
  intro n hn
  obtain ⟨s,u,eh,hu⟩ := large_type g h n
  have t := type_bound hx hy hz hi hw hv hn u eh
  have E : (∏ i, g (u.val i)) ^ 3 = (mass w u.val * mass v u.val)^2 := by
    rw [← prod_pow]
    simp_rw [hg,prod_mul_distrib,prod_pow,prod_mul_distrib]
    rw [mass,mass,prod_comm (f := fun i l => w l (u.val i)),
      prod_comm (f := fun i l => v l (u.val i))]
  have k := pow_le_pow_left₀ (pow_nonneg h.le n) hu 3
  rw [← pow_mul,mul_comm n, mul_pow,mul_pow,E] at k
  rw [← pow_mul,← pow_mul,mul_comm 3 (Fintype.card A),pow_mul (n+1:ℝ),
    mul_comm (1152^2:ℝ),mul_assoc]
  exact k.trans (mul_le_mul_of_nonneg_left t (by positivity))

end Corners.Coding
