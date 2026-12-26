module

public import Shannon.Target
public import Shannon.Flags
public import Shannon.Return

@[expose] public section

/-!
# Weighted subgraphs and binary flag systems

The labels below are actual subspace pairs. We require dimensions and
inclusion also at isolated vertices. Within a triple, either orientation
of the two patterns of `Classified` is permitted.
-/

noncomputable section

namespace Shannon.Layer
open Tensor Target Flags
attribute [scoped instance] Shannon.Flags.wordModule

abbrev Pair (ι : Type) := Space (ι → F) × Space (ι → F)

def Proper {ι : Type} [Fintype ι] (L : Pair ι) : Prop :=
  L.1 ≤ L.2 ∧ Module.finrank F L.1 = 2 ∧ Module.finrank F L.2 = 3

def FlagBound (V : Global cap) (g : ℝ) : Prop :=
  ∀ {β ι : Type} [Fintype β] [Fintype ι] (G : Model β) (w : β → ℝ) (L : β → Pair ι),
    (∀ i, 0 ≤ w i) → (∀ i, Proper (L i)) →
    (∀ i j k, G.H i j k → (i = j ∧ j = k) ∨
      Classified (L i) (L j) (L k) ∨ Classified (L i) (L k) (L j)) →
    g * ∑ i, w i ≤ G.price V w

def feedback (V : Global cap) (q g : ℝ) : Prop :=
  let M := A V 12 (24 + 12*q) (24 + 12*q)
  let R := 36*M + 8*S V 4 (S V 2 (S V 1 g))
  A V 96 R R / 4096 ≤ g

end Shannon.Layer
