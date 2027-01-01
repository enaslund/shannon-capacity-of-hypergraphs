module

public import Capflower.Polynomial

@[expose] public section

/-!
# The cyclic triangle in the parabolic comparison

Removing the all-distinct triple from CF leaves the directed 3-cycle D.
Read the sum of a capset letter and a letter of D. To go in the other
direction, rotate a binary pair three ways so each label receives both
weights. At (2,1) this gives the upper bound by the capset square.
-/

noncomputable section
namespace Shannon
open Tensor Target Signed
local notation "Θ" => capacity

/-- The proper weak triples are 001, 112 and 220 up to permutation. -/
def Cyclic3 : Weak (Fin 3) := fun a b c => (a = b ∧ b = c) ∨ (a + b + c).val = 1

namespace Capflower

def cycle : Graph := ⟨⟨Fin 3, Cyclic3, fun _ => .inl ⟨rfl,rfl⟩, fun _ => 1⟩, 0, one_pos⟩
abbrev cycleProduct := product cap cycle

private def sumMap : Weighted.Reading (blocks 3).val cycleProduct.val where
  word := fun (a,x) => (a-x,x)
  projects := by
    change ∀ i j k : Fin 3 × Fin 3, _
    simp only [Prod.forall, cycleProduct, Signed.product, Weighted.prod, blocks, Block, cap, ternary, cycle,
      Model.graph, CF, C3, Cyclic3]
    decide +kernel
  weights := by
    intro i
    change cap.val.mass _ * 1 = 1
    rw [cap_mass,one_mul]

private def tags : Graph :=
  ⟨⟨Fin 3, fun i j k => i = j ∧ j = k, fun _ => ⟨rfl,rfl⟩, fun _ => 1⟩, 0, one_pos⟩

private def representatives (a : Fin 3) : Unit ⊕ Unit → Fin 3 × Fin 2 :=
  Sum.elim (fun _ => (a,0)) (fun _ => (a-1,1))

private def tagMap (x y : NNReal) :
    Projection (tags.val.prod (Weighted.sun x y))
      ((Weighted.atom (x+y)).prod cycle.val) (fun _ => Binary.two x y) where
  map := fun i => representatives i.2
  projects := by
    change ∀ i j k : Unit × Fin 3, _
    simp only [Prod.forall, Sum.forall, forall_const, Binary.two, Weighted.pair, Weighted.prod,
      Weighted.sun, Weighted.atom, cycle, tags, Cyclic3, S2, representatives,
      Sum.elim_inl, Sum.elim_inr]
    simp only [forall_and]
    split_ands <;> decide +kernel
  within := by
    change ∀ i : Unit × Fin 3, _
    simp only [Prod.forall, Sum.forall, forall_const, Binary.two, Weighted.pair, Weighted.prod,
      Weighted.sun, Weighted.atom, tags, S2, representatives,
      Sum.elim_inl, Sum.elim_inr]
    decide +kernel
  weights := by
    change ∀ i : Unit × Fin 3, _
    rintro ⟨_,i⟩ (_ | _)
    · change 1 * x = x
      rw [one_mul]
    · change 1 * y = y
      rw [one_mul]

/-- Rotate a weighted binary alphabet through three positions.
Each cyclic letter receives the two weights, from disjoint copies. -/
theorem cycle_weight {T : Graph} (V : Global T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x+y) * V.val cycle ≤ 3 * S V x y := by
  have ha := Real.toNNReal_pos.mpr hy
  have hb : 0 < x.toNNReal + y.toNNReal := by positivity
  let a := atom _ hb
  let b := Binary.weighted x y hy
  let d : Graph := ⟨Binary.two x.toNNReal y.toNNReal, Sum.inr (), ha⟩
  have h : V.val a = x+y := by
    simp [a,V.atom_value,Real.coe_toNNReal _ hx,Real.coe_toNNReal _ hy.le]
  have ht : V.val tags ≤ 3 := by
    apply (V.bounds tags).2.trans
    change (∑ _i : Fin 3, (1 : ℝ)) ≤ 3
    simp
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (show 0 ≤ S V x y from ordered.nonneg V _))
  rw [← h, ← V.multiply a cycle (product a cycle) rfl, ordered_value V x y hy,
    ← Binary.value V (g := b) hy rfl, ← V.multiply tags b (product tags b) rfl]
  apply V.quotient _ _ (fun _ => d) (tagMap _ _)
  intro i
  change (((x.toNNReal + y.toNNReal) * 1 : NNReal) : ℝ) ≤ _
  rw [mul_one,NNReal.coe_add]
  exact Binary.two_bound V _ _ _

/-- Addition of the two letters gives the capflower label. -/
theorem cycle_lift {T : Graph} (V : Global T) :
    3 * V.val cf ≤ V.val cap * V.val cycle := by
  have h := (blocks_le V 3).trans (V.transport _ _ sumMap)
  rw [V.multiply cap cycle cycleProduct rfl] at h
  simpa using h

lemma cycle_mass : ∀ i, cycleProduct.val.mass i = 1 := by
  intro i
  change cap.val.mass i.1 * 1 = 1
  rw [cap_mass, one_mul]

end Capflower
open Capflower

/-- The product with the cyclic triangle lies between the two sides of the
parabolic comparison. Equality at the ends forces equality throughout. -/
theorem capflower_cycle_product :
    3 * Θ CF ≤ Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) ∧
    Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) ≤ Θ C3 ^ 2 := by
  change 3 * Θ CF ≤ Θ cycleProduct.val.H ∧ Θ cycleProduct.val.H ≤ _
  constructor
  · obtain ⟨V⟩ := global_exists cycleProduct
    rw [← V.exact_unweighted cycle_mass]
    rw [V.multiply cap cycle cycleProduct rfl]
    exact (mul_le_mul_of_nonneg_left (V.dominate cf fun _ => rfl)
      (by norm_num : (0:ℝ) ≤ 3)).trans (cycle_lift V)
  · obtain ⟨V⟩ := global_exists cap
    refine (V.dominate cycleProduct cycle_mass).trans ?_
    rw [V.multiply cap cycle cycleProduct rfl,← exact_cap V,pow_two]
    have h := cycle_weight V (by norm_num : (0:ℝ) ≤ 2) zero_lt_one
    apply mul_le_mul_of_nonneg_left _ (V.pos _).le
    linarith only [h,Target.two V, exact_cap V]

open Finset

private theorem cycle_card {n : ℕ} {ι : Type} [Fintype ι]
    {w : ι → Fin n → Fin 3} (hw : IsCode Cyclic3 w) :
    Fintype.card ι ≤ 2^n := by
  classical
  let x (i : ι) (a : Fin n) : ZMod 3 := (w i a).val
  let row (i : ι) (s : Finset (Fin n)) := ∏ a ∈ s, x i a
  have dual (j i : ι) :
      ∑ s : Finset (Fin n), row i s * ∏ a ∈ sᶜ, (1-x j a) = if i = j then 1 else 0 := by
    have p : (∏ a, (x i a + (1-x j a))) =
        ∑ s : Finset (Fin n), row i s * ∏ a ∈ sᶜ, (1-x j a) := by
      simp [row, prod_add, compl_eq_univ_sdiff]
    rw [← p]
    by_cases e : i = j
    · simp [e]
    rw [ite_eq_right e]
    by_contra h
    have t : ∀ a b : Fin 3, (a.val : ZMod 3) + (1 - b.val) ≠ 0 → Cyclic3 b b a := by
      unfold Cyclic3; decide
    exact e (hw j j i (fun a => t _ _ (prod_ne_zero_iff.mp h a (mem_univ _)))).2.symm
  have li : LinearIndependent (ZMod 3) row := by
    rw [Fintype.linearIndependent_iff]
    intro f h j
    have e (s : Finset (Fin n)) : ∑ i, f i * row i s = 0 := by
      simpa [Finset.sum_apply] using congrFun h s
    have q : ∑ s : Finset (Fin n), (∑ i, f i * row i s) * ∏ a ∈ sᶜ, (1-x j a) = 0 :=
      by simp [e]
    simp only [sum_mul,mul_assoc] at q
    rw [sum_comm] at q
    simpa only [← mul_sum,dual,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using q
  simpa [Module.finrank_pi] using li.fintype_card_le_finrank

/-- A repeated word and a second word give a matrix of rank at most two per site. -/
theorem cyclic3_le_two : Θ Cyclic3 ≤ 2 := by
  apply capacity_le (by norm_num)
  intro n _ ι _ w hw
  exact_mod_cast cycle_card hw
end Shannon
