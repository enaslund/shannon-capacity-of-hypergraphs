module

public import Shannon.FlowerGates
public import Mathlib.Data.Nat.BitIndices

@[expose] public section

/-!
# A common carrier for every subset of positions

Assignments use four slots at each position, repeating letters on a
smaller alphabet. A subset of positions controls both the reading
relation and the product of weights. Prices can therefore be carried
between different orders by inserting one position at a time.
-/

namespace Shannon.Flower.Wide
open Tensor Region Adm.Partition

variable {b : Book} {M : Panel b} {α : Type} {D : Host α}
  {p r : α → Prop} {a : Quote}

/-- A price is attainable inside the specified part of a carrier. -/
def Paid (M : Panel b) (D : Host α) (p : α → Prop) (a : Quote) :=
  ∃ x, Can M.V D p x ∧ M.L a x

lemma Paid.empty : Paid M D p .idle := ⟨0,Can.zero,M.zero⟩

lemma Paid.weaken (h : Paid M D p a) (j : ∀ x, p x → r x) : Paid M D r a := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨v,hv.weaken j,e⟩

instance decidableReading (g : Kind) :
    ∀ x y z, Decidable (g.model.H x y z) := by
  cases g
  · change ∀ i j k : Fin 2, Decidable (S2 i j k)
    unfold S2
    infer_instance
  · change ∀ i j k : Fin 3, Decidable (Ak 2 i j k)
    infer_instance
  · change ∀ i j k : Fin 4, Decidable (Adm.evenRel i j k)
    infer_instance
  · change ∀ i j k : Fin 4, Decidable (Seeds.H i j k)
    unfold Seeds.H
    infer_instance
  · change ∀ i j k : Fin 3, Decidable (segment.H i j k)
    unfold segment Seeds.segment
    infer_instance
  · change ∀ i j k : Fin 3, Decidable (C3 i j k)
    unfold C3
    infer_instance

namespace Parity

abbrev Word := ℕ → Fin 4

def bits (m : ℕ) := m.bitIndices.toFinset

def rel (g : Kind) (x y z : Fin 4) : Prop :=
  g.model.H (Fin.ofNat g.size x.val) (Fin.ofNat g.size y.val) (Fin.ofNat g.size z.val)

instance (g x y z) : Decidable (rel g x y z) := by unfold rel; infer_instance

end Parity
end Shannon.Flower.Wide
