module

public import Shannon.Valuation
public import Shannon.Values

@[expose] public section

/-!
# Splitting a set into ordered sections
-/

namespace Shannon
open Finset Graph
noncomputable section

def Graph.part (G : Graph) (S : Set G) : Graph where
  Letter := S
  finite := Fintype.ofFinite _
  H i j k := G.H i.val j.val k.val
  diag _ := G.diag _

def Valuation.mass (V : Valuation) (G : Graph) (S : Set G) : ℝ := V.val (G.part S)

variable {ι : Type} [Fintype ι]

lemma rank_real (w : ι → ℝ) : ∃ r : ι → ℕ, ∀ i j, w i < w j → r i < r j := by
  let s (i : ι) := univ.filter (fun j => w j < w i)
  refine ⟨fun i => (s i).card, fun i j h => card_lt_card ⟨?_, ?_⟩⟩
  · exact fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans h⟩
  · exact fun h' => (lt_irrefl _) (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ i,h⟩))).2

namespace Valuation
variable (V : Valuation) (G F : Graph)

@[simp] lemma mass_univ : V.mass G Set.univ = V.val G :=
  V.eq (G := G.part Set.univ) (F := G) (f := fun x => x.val)
    (g := fun x => ⟨x,Set.mem_univ _⟩) (fun _ _ _ e => e) (fun _ _ _ e => e)

@[simp] lemma mass_empty : V.mass G ∅ = 0 := by
  have : IsEmpty (G.part ∅) := ⟨fun x => x.property⟩
  exact le_antisymm (by simpa [mass] using (V.bounds (G.part ∅)).2) (V.nonneg _)

lemma mass_nonneg (S : Set G) : 0 ≤ V.mass G S := V.nonneg _

lemma sections (S : Set (F ⊠ G)) (W : F → ℝ)
    (ord : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (F ⊠ G).H x y z →
      W x.1 < W y.1 ∨ W z.1 < W y.1 ∨ (x.1 = y.1 ∧ y.1 = z.1)) :
    ∑ i : F, V.mass G {x | (i,x) ∈ S} ≤ V.mass (F ⊠ G) S := by
  obtain ⟨r,hr⟩ := rank_real W
  let B := fun i : F => G.part {x | (i,x) ∈ S}
  let f : ∀ i, B i → (F ⊠ G).part S := fun i x => ⟨(i,x.val),x.property⟩
  have h : Blocks ((F ⊠ G).part S) B f r := by
    refine ⟨fun _ _ _ _ e => e.2, ?_⟩
    intro i j k x y z h
    exact (ord _ x.property _ y.property _ z.property h).imp
      (hr i j) (fun q => q.imp (hr k j) id)
  exact V.quotient h

end Valuation
end
end Shannon
