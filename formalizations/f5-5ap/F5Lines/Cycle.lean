module

public import F5Lines.Stages

/-!
# The three-ratio contradiction

If each proposed return is met, multiply the three price inequalities.
The bit prices cancel, leaving an impossible strict integer comparison.
Every possible failed return has a checked finite continuation.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Cert

variable {V : Price}

theorem Move.returns {m : Move} (h : m.d.Sound V) (hq : 0 < m.q) (hr : ¬m.Fails V) :
    m.factor * V.v (B 1 m.output) ≤ m.d.cost * V.v (B 1 m.input) := by
  apply h.budget.step (by unfold input; positivity) (by unfold factor; positivity)
    (m.factor_eq hq).ge
  exact (not_le.mp hr).le

private theorem cancel {a b c x y z C : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hC : 0 ≤ C)
    (h₁ : a*y ≤ C*x) (h₂ : b*z ≤ C*y) (h₃ : c*x ≤ C*z) :
    a*b*c ≤ C^3 := by
  apply le_of_mul_le_mul_right _ (show 0 < x*y*z by positivity)
  calc
    _ = a*y*(b*z)*(c*x) := by ring
    _ ≤ C*x*(C*y)*(C*z) :=
      mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem product : row₀.d.cost ^ 3 < row₀.factor * row₁.factor * row₂.factor := by
  let k := 2/((M:ℝ)*S)
  have hk : 0 < k := div_pos (by norm_num) (mul_pos Mpos Spos)
  have e {m : Move} (h : m.q = S) : m.factor = k * m.growth := by
    rw [Move.factor, h]
    unfold k
    ring
  have u : row₀.d.cost = k * (4*(targetN:ℝ)^2*S) := by
    rw [Data.cost, show row₀.d.half = 4*targetN^2 by rfl]
    push_cast
    unfold k
    have := Spos
    have := Mpos
    field_simp
  have h : (4*targetN^2*S)^3 < row₀.growth * row₁.growth * row₂.growth := by decide +kernel
  have hh : (4*(targetN:ℝ)^2*S)^3 < (row₀.growth:ℝ) * row₁.growth * row₂.growth := by
    exact_mod_cast h
  rw [u, mul_pow, e (m := row₀) rfl, e (m := row₁) rfl, e (m := row₂) rfl]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hh (pow_pos hk 3))
  ring

theorem failure (h₀ : row₀.d.Sound V) (h₁ : row₁.d.Sound V) (h₂ : row₂.d.Sound V) :
    row₀.Fails V ∨ row₁.Fails V ∨ row₂.Fails V := by
  by_contra! h
  have hq : 0 < S := by decide +kernel
  have h₀' := Move.returns (m := row₀) h₀ hq h.1
  have h₁' := Move.returns (m := row₁) h₁ hq h.2.1
  have h₂' := Move.returns (m := row₂) h₂ hq h.2.2
  refine product.not_ge (cancel (x := V.v (B 1 row₀.input))
    (y := V.v (B 1 row₁.input)) (z := V.v (B 1 row₂.input))
    ?_ ?_ (V.B_pos _) (V.B_pos _) (V.B_pos _) ?_ h₀' h₁' h₂')
  all_goals first | unfold Move.factor; positivity | unfold Data.cost; positivity

set_option maxRecDepth 4096 in
theorem impossible (h : V.v zeroSum ≤ target) : False := by
  obtain ⟨h₃, h₄⟩ := initial_steps h
  have a : row₀.d.Sound V := sound_stage h h₃ 3
  have b : row₁.d.Sound V := sound_stage h h₃ 3
  have c : row₂.d.Sound V := sound_stage h h₄ 4
  rcases failure a b c with e|e|e
  · exact branch_impossible (i := 3) h a e (by decide +kernel)
  · exact branch_impossible (i := 3) h b e (by decide +kernel)
  · exact branch_impossible (i := 4) h c e (by decide +kernel)

theorem lower : target < capacity Z := by
  obtain ⟨V, h⟩ := attain zdiag
  rw [← h]
  exact lt_of_not_ge impossible

end Shannon.Lines.Cert
