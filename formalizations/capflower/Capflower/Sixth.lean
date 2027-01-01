module

public import Capflower.Comparisons

@[expose] public section

/-!
# The signed comparison

In the binary square use 11 as the center, 01 and 10 as one arm, and
00 as the other. The first arm is independent. Average the arms, then
fill the center up to their common weight.
-/

noncomputable section
namespace Shannon
open Tensor Target
local notation "Θ" => capacity

namespace Capflower
open Signed

private def square (x y : NNReal) (hx : 0 < x) (hy : 0 < y) :
    Weighted.Reading
      (triple (atom (y*y) (by positivity))
        (pair false (atom (x*y) (by positivity)) (atom (y*x) (by positivity)))
        (atom (x*x) (by positivity))).val
      (product (sun x y hx) (sun x y hx)).val where
  word := (Sum.elim (fun _ => (1,1))
    (Sum.elim (Sum.elim (fun _ => (0,1)) (fun _ => (1,0))) (fun _ => (0,0))) :
      Unit ⊕ (Unit ⊕ Unit) ⊕ Unit → Fin 2 × Fin 2)
  projects := by
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Signed.product, triple, pair, sun, atom,
      forall_const,
      Weighted.prod, Weighted.triple, Weighted.pair, Weighted.sun, Weighted.atom, S2]
    split_ands <;> decide +kernel
  weights := by rintro (_ | ((_ | _) | _)) <;> rfl

variable {T : Graph} (V : Global T)

theorem binary_square {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    A V (y^2) (2*x*y) (x^2) ≤ S V x y ^ 2 := by
  let X := sun x.toNNReal y.toNNReal (Real.toNNReal_pos.mpr hx)
  rw [A_eq V (pow_pos hy _), ordered_value V _ _ hy, ← Binary.value V (g := X) hy rfl,
    pow_two (V.val X), ← V.multiply X X (product X X) rfl]
  refine le_trans (V.signed_triple ?_ ?_ ?_) (V.transport _ _
    (square _ _ (Real.toNNReal_pos.mpr hx) (Real.toNNReal_pos.mpr hy)))
  · rw [V.atom_value]
    rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_mul, Real.coe_toNNReal _ hy.le, pow_two]
  · rw [V.additive _ _ _ rfl, V.atom_value, V.atom_value, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hx.le, Real.coe_toNNReal _ hy.le]
    linarith
  · rw [V.atom_value]
    rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_mul, Real.coe_toNNReal _ hx.le, pow_two]

private lemma fill_center {a m : ℝ} (ha : 0 ≤ a) (h : a ≤ m) :
    a + m * (Θ (Ak 2) - 1) ≤ A V a m m := by
  have hm := ha.trans h
  have h₀ : Θ (Ak 2) ≤ A V 1 1 1 := by
    rw [A, Target.signed.eq V ⟨0,zero_lt_one⟩]
    refine V.dominate (Target.signed.graph ![1,1,1] ⟨0,zero_lt_one⟩) ?_
    change ∀ i : Fin 3, (![1,1,1] i : ℝ).toNNReal = 1
    intro i
    fin_cases i <;> simp
  have hu : ∀ i : Fin 3, 0 ≤ ![a,m,m] i := by intro i; fin_cases i <;> assumption
  have hv : ∀ i : Fin 3, 0 ≤ ![m-a,0,0] i := by
    intro i
    fin_cases i <;> simp [h]
  suffices m * A V 1 1 1 ≤ A V a m m + (m-a) by
    linarith only [this,mul_le_mul_of_nonneg_left h₀ hm]
  rw [A, ← Target.signed.scale V _ hm]
  refine (Target.signed.combine V hu hv ?_).trans
    (add_le_add_right ((Target.signed.upper V hv).trans ?_) _)
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_succ]

theorem sixth {g : ℝ} (hg : 0 < g) (h : g ≤ V.val cap) :
    g^2 + 2 * V.val cf * (g + V.val cf) * (Θ (Ak 2) - 1) ≤ V.val cf ^ 6 := by
  let x := 2 * V.val cf
  have hx : 0 < x := mul_pos (by norm_num) (V.pos cf)
  have hgx : g ≤ x := h.trans (cap_le_twice V)
  have hm : g^2 ≤ (2*x*g + x^2)/2 := by nlinarith
  have hs := cube_at V h
  rw [show 2 * V.val cf * (g + V.val cf) = (2*x*g + x^2)/2 by unfold x; ring,
    show (6:ℕ) = 3 * 2 from rfl, pow_mul]
  exact (fill_center V (sq_nonneg g) hm).trans
    (((endpointLaws V).average _ _ _ (sq_nonneg g) (by positivity) (sq_nonneg x)).trans
      ((binary_square V hx hg).trans (pow_le_pow_left₀ (ordered.nonneg V _) hs 2)))

end Capflower

open Capflower

/-- The signed relation A₂ contributes through the square of the nine-word cube. -/
theorem capflower_sixth :
    Θ C3 ^ 2 + 2 * Θ CF * (Θ C3 + Θ CF) * (Θ (Ak 2) - 1) ≤ Θ CF ^ 6 := by
  obtain ⟨V⟩ := global_exists cf
  rw [← exact_cf V]
  exact sixth V (zero_lt_one.trans_le (one_le_capacity C3_diag)) (cap_le V)

end Shannon
