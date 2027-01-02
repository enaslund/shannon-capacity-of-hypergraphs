module

public import F5Lines.Returns
public import F5Lines.Positions

/-!
# Propagation of a price bound

For an equal-ratio step two applications of the transfer suffice.
If the second output improved the ratio, use that larger ratio in a
second transfer. The first output then improves strictly as well.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset

theorem Price.J_lower (V : Price) (a b : ℝ) : a + 2*b ≤ V.v (J a b) := by
  have h : (J a b).Indep Mark.base := by
    intro x hx i j
    exact Mark.base_inj (Mark.plain_column (x := Mark.base ∘ x) hx
      (fun _ => (show ∀ d, Mark.flag (Mark.base d) = false by decide) _) i j)
  apply le_trans _ (V.code h)
  rw [Fin.sum_univ_three]
  change a + 2*b ≤ max a 0 + max b 0 + max b 0
  linarith [le_max_left a 0, le_max_left b 0]

namespace Table
variable {a b c f C z z' r k : ℝ} {V : Price}

/-- A bound on the cost of the two auxiliary factors. -/
structure Budget (V : Price) (C a b c f : ℝ) : Prop where
  a₀ : 0 ≤ a
  b₀ : 0 ≤ b
  c₀ : 0 ≤ c
  f₀ : 0 ≤ f
  bound : V.v (block a b c f) * V.v zeroSum ≤ C

namespace Budget
variable (D : Budget V C a b c f)
include D

theorem step (hz : 0 ≤ z) (hk : 0 ≤ k) (hu : k ≤ U a b c f z)
    (hy : k*r ≤ Y V a b c f z) : k * V.v (B 1 r) ≤ C * V.v (B 1 z) := by
  have hw (i) : 0 ≤ w a b c f i := by
    fin_cases i
    · exact D.a₀
    · exact D.b₀
    · exact D.c₀
    · exact D.f₀
  rw [← V.B_scale hk]
  apply le_trans _ (mul_le_mul_of_nonneg_right D.bound (V.nn _))
  rw [mul_assoc, mul_comm (V.v zeroSum)]
  apply le_trans _ (transfer V hw hz)
  apply V.weigh_le (G := bits)
  intro i
  change Bool at i
  cases i
  · exact hu
  · exact hy

theorem mono (e : z ≤ z') : Y V a b c f z ≤ Y V a b c f z' := by
  have h := mul_le_mul_of_nonneg_left e D.c₀
  have hn : L V a b c z ≤ L V a b c z' := by
    apply V.weigh_le (G := four)
    intro i
    change Lines.D at i
    fin_cases i
    · exact add_le_add le_rfl h
    · exact add_le_add le_rfl h
    · exact h
    · exact h
  apply V.weigh_le (G := five)
  intro i
  unfold w5
  split
  · exact hn
  · exact mul_le_mul_of_nonneg_left e D.f₀

theorem equal (hab : 0 < a+b) (hz : 0 < z) (hu : U a b c f z = C) :
    Y V a b c f z ≤ U a b c f z * z := by
  rw [hu]
  have hc : 0 < C := by
    rw [← hu, U]
    have := D.c₀
    have := D.f₀
    positivity
  by_contra! he
  let r := Y V a b c f z / C
  have hr : z < r := (lt_div_iff₀ hc).mpr (by rwa [mul_comm])
  have hb := D.step (r := r) hz.le hc.le hu.ge (mul_div_cancel₀ _ hc.ne').le
  let k := min (U a b c f r) (Y V a b c f z / z)
  have hk : C < k := by
    refine lt_min ?_ ((lt_div_iff₀ hz).mpr he)
    rw [← hu]
    unfold U
    linarith [mul_lt_mul_of_pos_left hr hab]
  have hy : k*z ≤ Y V a b c f r :=
    ((le_div_iff₀ hz).mp (min_le_right _ _)).trans (D.mono hr.le)
  have h := D.step (hz.trans hr).le (hc.trans hk).le (min_le_left _ _) hy
  exact (mul_lt_mul_of_pos_right hk (V.B_pos _)).not_ge (h.trans hb)

end Budget

/-- Recover the price of the four-letter part by subtracting the
ordinary contribution, then the gain if its ratio test holds. -/
theorem residual {δ θ : ℝ} (hf : 0 ≤ f*z)
    (hy : Y V a b c f z ≤ U a b c f z * r)
    (hg : δ = 0 ∨ Gain V θ δ ∧ U a b c f z * r ≤ (θ+2)*(f*z)) :
    L V a b c z ≤ U a b c f z * r - (2+δ)*(f*z) := by
  have hl := (V.J_lower (L V a b c z) (f*z)).trans hy
  rcases hg with he|⟨gain, ht⟩
  · rw [he]
    linarith
  have hr : L V a b c z ≤ θ*(f*z) := by linarith
  exact le_sub_iff_add_le.mpr ((gain.apply hf hr).trans hy)

theorem normalize {h l e : ℝ} (hr : 0 < r) (hy : L V a b c z ≤ r)
    (hh : r*h ≤ 2*(a+c*z)) (hl : r*l ≤ 2*(b+c*z)) (he : r*e ≤ 2*(c*z)) :
    V.v (H h l e) ≤ 2 := by
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ 2 * L V a b c z := by
      apply V.scale_le (G := four) hr.le (by norm_num)
      intro i
      change D at i
      fin_cases i <;> first | exact hh | exact hl | exact he
    _ ≤ r * 2 := by linarith

end Table
end Shannon.Lines
