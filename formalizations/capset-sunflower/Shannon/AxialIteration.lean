module

public import Shannon.AxialBase

@[expose] public section

/-!
# Iterating the two directions

Keep separate prices for all six arms along a finite prefix. For the
continuation, both directions can use the same contact. Restricting to
the two arms with all the exclusions then gives a common residual
estimate by adding the inequalities for the two opposite orders.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target

variable {V : Global cap} {h : ℝ} {p : Role → ℝ}

def Fit (V : Global cap) (h : ℝ) (p : Role → ℝ) :=
  ∃ (G : Graph) (R : Supports G), Priced R V p ∧ V.val G ≤ h

theorem start (V : Global cap) (t : Contact V) :
    Fit V (capacity C3 ^ 6 / t.y) (Base.prices V t.v) :=
  ⟨_, _, Base.initial_priced t.vp V, Base.cost V t⟩

lemma Fit.pos (u : Fit V h p) (i : Role) : 0 < p i := by
  obtain ⟨_, _, hp, _⟩ := u
  exact (hp i 0).pos

/-- A pair of ordered positions divides the cost by the two contact ordinates. -/
lemma Step.bill {G : Graph} (x y : Contact V) (hG : V.val G ≤ h) :
    V.val (Step.bitGraph x.v y.v G) ≤ h / (x.y * y.y) := by
  rw [Step.bitGraph, V.multiply (Binary.sun x.v) (Signed.product (Binary.sun y.v) G) _ rfl,
    V.multiply (Binary.sun y.v) G (Signed.product (Binary.sun y.v) G) rfl]
  change Binary.s V x.v * (Binary.s V y.v * V.val G) ≤ _
  rw [x.bill, y.bill, one_div, one_div, ← mul_assoc, ← mul_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hG (mul_pos x.yp y.yp).le

theorem Fit.step (u : Fit V h p) (x y : Contact V) :
    Fit V (h / (x.y * y.y)) (Step.price V x.v y.v p) := by
  obtain ⟨G, R, hp, hG⟩ := u
  exact ⟨_, _, Step.prices x.v y.v R x.vp y.vp hp, Step.bill x y hG⟩

def restrict : Role → Role := ![0, 1, 1, 1, 4, 4, 4]

lemma allow_restrict : ∀ i j k d, allow (restrict i) (restrict j) (restrict k) d = true →
    allow i j k d = true := by
  simp only [Prod.forall]
  decide +kernel

private theorem Fit.restrict_arms (u : Fit V h p) : Fit V h (p ∘ restrict) := by
  obtain ⟨G, R, hp, hG⟩ := u
  exact ⟨G, ⟨fun i => R.part (restrict i), fun a b c h => allow_restrict _ _ _ _ (R.test a b c h)⟩,
    fun i => hp (restrict i), hG⟩

def residuals (V : Global cap) : Set ℝ :=
  {z | ∃ h p, Fit V h p ∧ z = (h - (p 1 + p 4) / 2) / p 0}

def tail (V : Global cap) := sInf (residuals V)

private theorem nonempty (V : Global cap) : (residuals V).Nonempty := by
  obtain ⟨t, _⟩ := Contact.exists_at V (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  exact ⟨_, _, _, start V t, rfl⟩

private theorem nonneg (V : Global cap) : 0 ∈ lowerBounds (residuals V) := by
  rintro _ ⟨h, p, u, rfl⟩
  refine div_nonneg (sub_nonneg.mpr ?_) (u.pos 0).le
  obtain ⟨G, R, hp, hG⟩ := u
  have le (i : Role) := ((hp i 0).bound G id (by intros; assumption) (by intros; rfl)).trans hG
  linarith only [le 1, le 4]

theorem tail_nonneg (V : Global cap) : 0 ≤ tail V :=
  le_csInf (nonempty V) (nonneg V)

theorem Fit.close (u : Fit V h p) : (p 1 + p 4) / 2 + p 0 * tail V ≤ h := by
  have le : tail V ≤ (h - (p 1 + p 4) / 2) / p 0 :=
    csInf_le ⟨_, nonneg V⟩ ⟨_, _, u, rfl⟩
  linarith only [(le_div_iff₀' (u.pos 0)).mp le]

private theorem paired (t : Contact V) {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (a + b) / 2 + (1 - t.p) * t.v * d ≤
      (Step.arm V t.v t.v d a b b a + Step.arm V t.v t.v d b a a b) / 2 * t.y ^ 2 := by
  have hv := t.vp
  have h₁ : 0 < b + t.v * d := by positivity
  have h₂ : 0 < a + t.v * d := by positivity
  have h₃ := sp (a := t.v * a) V h₁
  have h₄ := sp (a := t.v * b) V h₂
  have h := add_le_add (t.normalized h₃.le h₄) (t.normalized h₄.le h₃)
  unfold Step.arm
  linarith only [mul_le_mul_of_nonneg_left h t.yp.le, t.normalized ha.le h₁, t.normalized hb.le h₂]

theorem tail_step (t : Contact V) : tail V * t.y ^ 2 + (1 - t.p) * t.v ≤ tail V := by
  apply le_csInf (nonempty V)
  rintro _ ⟨h, p, u, rfl⟩
  have hw := (u.restrict_arms.step t t).close
  rw [← pow_two, le_div_iff₀ (sq_pos_of_pos t.yp)] at hw
  change ((Step.arm V t.v t.v (p 0) (p 1) (p 4) (p 4) (p 1) +
    Step.arm V t.v t.v (p 0) (p 4) (p 1) (p 1) (p 4)) / 2 + p 0 * tail V) * t.y ^ 2 ≤ h at hw
  apply (le_div_iff₀ (u.pos 0)).mpr
  linarith only [hw, paired t (u.pos 1) (u.pos 4) (u.pos 0)]

theorem tail_lower (V : Global cap) : 1 / 4 ≤ tail V := by
  obtain ⟨t, e⟩ := Contact.exists_at V (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hv : 1 / 2 ≤ t.v := (le_div_iff₀ t.yp).mpr (by linarith [t.y_le, t.px])
  have h := tail_step t
  rw [e] at h
  linarith only [hv, h, mul_nonneg (tail_nonneg V) (sq_nonneg t.y)]

theorem tail_upper (V : Global cap) (hi : capacity C3 ≤ 9 / 4) : tail V ≤ 128 := by
  obtain ⟨t, _⟩ := Contact.exists_at V (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have u := start V t
  have h : capacity C3 ^ 6 / t.y ≤ 300 := by
    rw [div_le_iff₀ t.yp]
    exact (pow_le_pow_left₀ (zero_le_one.trans (one_le_capacity C3_diag)) hi 6).trans
      (by linarith [t.py])
  have h₀ : Base.prices V t.v 0 = 8 + 2 * t.v := rfl
  have hc := u.close
  rw [h₀] at hc
  linarith only [h, hc, u.pos 1, u.pos 4, mul_nonneg t.vp.le (tail_nonneg V)]

end Shannon.Axial
