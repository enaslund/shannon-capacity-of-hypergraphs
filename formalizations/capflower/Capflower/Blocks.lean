module

public import Shannon.Target

@[expose] public section

/-!
# Capflower and independent blocks

We use one simultaneous valuation throughout a comparison. It is multiplicative
on products, dominates the unweighted capacities, and can be chosen to attain
equality on one specified graph.

A block of size `m` over a label consists of `m` independent letters. A weak
triple of letters must give weak labels, and within one block must be diagonal.
-/

noncomputable section
namespace Shannon

/-- The nonconstant weak triples, up to permutation, are 001, 112, 220 and 012. -/
def CF : Weak (Fin 3) := fun a b c => (a + b + c).val ≠ 2

theorem CF_diag : ∀ a, CF a a a := by unfold CF; decide

namespace Capflower
open Tensor Target

def cf : Graph := ⟨⟨Fin 3, CF, CF_diag, fun _ => 1⟩, 0, zero_lt_one⟩

def Block {m : ℕ} (x y z : Fin 3 × Fin m) : Prop :=
  CF x.1 y.1 z.1 ∧ (x.1 = y.1 → y.1 = z.1 → x.2 = y.2 ∧ y.2 = z.2)

def blocks (m : ℕ) [NeZero m] : Graph :=
  ⟨⟨Fin 3 × Fin m, Block, fun _ => ⟨CF_diag _, fun _ _ => ⟨rfl,rfl⟩⟩, fun _ => 1⟩,
    (0,0), zero_lt_one⟩

private def discrete (m : ℕ) [NeZero m] : Graph :=
  ⟨⟨Fin m, fun x y z => x = y ∧ y = z, fun _ => ⟨rfl,rfl⟩, fun _ => 1⟩, 0, zero_lt_one⟩

variable {T : Graph} (V : Global T)

lemma exact_cf (V : Global cf) : V.val cf = capacity CF :=
  V.exact_unweighted fun _ => rfl

lemma cap_mass (i : cap.val.Letter) : cap.val.mass i = 1 := by
  change ( (![1,1,1] (i : Fin 3) : ℝ).toNNReal ) = 1
  fin_cases i <;> simp

lemma cap_le : capacity C3 ≤ V.val cap := V.dominate cap cap_mass

lemma cap_upper : V.val cap ≤ 3 := by
  refine (V.bounds cap).2.trans ?_
  simp only [massSum, cap_mass]
  change (∑ _ : Fin 3, ((1 : NNReal) : ℝ)) ≤ 3
  simp

lemma sun_le : capacity S2 ≤ S V 1 1 := by
  rw [S, ordered.eq V ⟨0, zero_lt_one⟩]
  refine V.dominate (ordered.graph ![1,1] ⟨0, zero_lt_one⟩) ?_
  change ∀ i : Fin 2, (![1,1] i : ℝ).toNNReal = 1
  intro i
  fin_cases i <;> simp

/-- Passing to the labels multiplies the lower bound by the common block size. -/
lemma blocks_le (m : ℕ) [NeZero m] : (m : ℝ) * V.val cf ≤ V.val (blocks m) := by
  have h : (m : ℝ) ≤ V.val (discrete m) := by
    have hcode : IsCode (discrete m).val.H (fun i : Fin m => fun _ : Fin 1 => i) :=
      fun _ _ _ hw => hw 0
    simpa [discrete] using V.code_bound _ (by decide : 0 < 1) _ hcode
  let a := Signed.atom m (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))
  have ha : V.val a = m := by simp [a, V.atom_value]
  rw [← ha, ← V.multiply a cf (Signed.product a cf) rfl]
  refine V.quotient _ _ (fun _ => discrete m) ⟨fun i j => (i.2, j),
    fun _ _ _ _ _ _ h => ⟨trivial,h.1⟩, fun _ _ _ _ h => h.2 rfl rfl, fun _ _ => rfl⟩ ?_
  intro i
  change (((m : NNReal) * 1 : NNReal) : ℝ) ≤ _
  simpa using h

end Capflower
end Shannon
