module

public import Petals.Capacity
public import Shannon.Capacity

/-!
# Repricing the admissible relation

Give a zero symbol 45 choices and either nonzero symbol 116 choices.
Writing 116 as 45 + 71 on the zero symbols, each term in the expansion
is the weighted size of a code shortened at fixed zeros.
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Four
open Finset

def price (t : Fin 3) : ℝ := if t = 0 then 45 else 116

def Triple {ι α : Type} (w : ι → α → Fin 3) : Prop :=
  ∀ i j l, (∀ c, Ak 2 (w i c) (w j c) (w l c)) → i = j ∧ j = l

def cost {ι α : Type} [Fintype ι] [Fintype α] (w : ι → α → Fin 3) :=
  ∑ i, ∏ j, price (w i j)

variable {R : ℝ}

private lemma reprice (hR : 0 ≤ R)
    (h : ∀ (ι α : Type) [Fintype ι] [Fintype α] (w : ι → α → Fin 3),
      Triple w → cost w ≤ R ^ Fintype.card α) :
    capacity (Ak 2) ≤ (R+71)/116 := by
  apply capacity_le (by positivity)
  intro n _ ι _ w hw
  classical
  let f (i : ι) (j : Fin n) := price (w i j)
  let g (i : ι) (j : Fin n) : ℝ := if w i j = 0 then 71 else 0
  have part (s : Finset (Fin n)) :
      (∑ i, (∏ j ∈ s, f i j) * ∏ j ∈ univ \ s, g i j) ≤
        (∏ _ ∈ s, R) * ∏ _ ∈ univ \ s, (71 : ℝ) := by
    let A := univ.filter fun i => ∀ j ∈ univ \ s, w i j = 0
    let v (i : A) (j : s) := w i j
    have hv : Triple v := by
      intro i j l he
      have hz (a : A) (c : Fin n) (hc : c ∉ s) : w a c = 0 :=
        (mem_filter.mp a.property).2 c (mem_sdiff.mpr ⟨mem_univ _,hc⟩)
      obtain ⟨h₁,h₂⟩ := hw i j l fun c => by
        by_cases hc : c ∈ s
        · exact he ⟨c,hc⟩
        · rw [hz i c hc, hz j c hc, hz l c hc]
          exact Ak_diag 2 0
      exact ⟨Subtype.ext h₁,Subtype.ext h₂⟩
    have e : cost v = ∑ i ∈ A, ∏ j ∈ s, f i j := by
      rw [← sum_attach]
      apply sum_congr rfl
      intro i _
      exact prod_attach s (f i)
    have hh := h _ _ v hv
    rw [e, Fintype.card_coe] at hh
    simp only [g, prod_ite_zero, mul_ite, mul_zero, ← sum_filter, ← sum_mul,prod_const]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have expand : (Fintype.card ι : ℝ) * 116^n = ∑ i, ∏ j, (f i j + g i j) := by
    have eq (i : ι) (j : Fin n) : f i j + g i j = 116 := by
      unfold f price g
      split <;> norm_num
    simp [eq]
  rw [div_pow, le_div_iff₀ (by positivity),expand]
  simp_rw [prod_add]
  rw [sum_comm]
  refine (sum_le_sum fun s _ => part s).trans_eq ?_
  rw [← prod_add]
  simp

/-- Some positive-length code exceeds rate R at the required prices. -/
theorem priced_code (hR : 0 ≤ R) (ha : (R+71)/116 < capacity (Ak 2)) :
    ∃ (ι α : Type) (_ : Fintype ι) (_ : Fintype α) (w : ι → α → Fin 3),
      0 < Fintype.card α ∧ Triple w ∧ R ^ Fintype.card α ≤ cost w := by
  classical
  by_contra! bad
  apply ha.not_ge
  apply reprice hR
  intro ι α _ _ w hw
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h|h
  · have := Fintype.card_eq_zero_iff.mp h
    have hc : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun i j =>
      (hw i j j fun c => isEmptyElim c).1
    simpa [cost] using (show (Fintype.card ι : ℝ) ≤ 1 by exact_mod_cast hc)
  · exact (bad ι α _ _ w h hw).le

end Shannon.Petals.Four
