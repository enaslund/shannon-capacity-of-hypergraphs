module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Bounded colorings detecting triangles

After deleting few ordered pairs, three edges whose endpoints have matching
colors certify an actual triangle in the original graph. We use Mathlib's
regularity and counting lemmas. The palette size is independent of the graph.
-/

@[expose] public section
noncomputable section
namespace Corners.Regularity
open SimpleGraph SzemerediRegularity Finset
open scoped Classical

variable {V : Type} [Fintype V] {ε : ℝ}

def Detects (G : SimpleGraph V) {B : ℕ} (c : V → Fin B) (D : Finset (V × V)) : Prop :=
  ∀ x y x' z y' z', c x = c x' → c y = c y' → c z = c z' →
    G.Adj x y → G.Adj x' z → G.Adj y' z' →
    (x,y) ∉ D → (x',z) ∉ D → (y',z') ∉ D →
      ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w

lemma ordered [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph V) [DecidableRel H.Adj] (h : H ≤ G) :
    ((univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2)).card : ℝ) =
      2 * (G.edgeFinset.card - (H.edgeFinset.card:ℝ)) := by
  rw [filter_and_not,cast_card_sdiff,mul_sub]
  · norm_cast
    rw [two_mul_card_edgeFinset,two_mul_card_edgeFinset]
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hp).2⟩

lemma detect [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) (hε : 0 < ε) (he : ε ≤ 1)
    {B : ℕ} (c : V → Fin B) (hc : ∀ x y, c x = c y → P.part x = P.part y) :
    Detects G c (univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧
      ¬ (G.regularityReduced P (ε/8) (ε/4)).Adj p.1 p.2)) := by
  intro x y x' z y' z' hx hy hz g₁ g₂ g₃ h₁ h₂ h₃
  let R := G.regularityReduced P (ε/8) (ε/4)
  have good (i j : V) (g : G.Adj i j)
      (h : (i,j) ∉ univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ ¬ R.Adj p.1 p.2) :
      2*(ε/8) ≤ G.edgeDensity (P.part i) (P.part j) ∧ G.IsUniform (ε/8) (P.part i) (P.part j) := by
    have h' : R.Adj i j := by
      by_contra e
      exact h (mem_filter.mpr ⟨mem_univ _,g,e⟩)
    obtain ⟨_,s,hs,t,ht,hi,hj,_,hu,hd⟩ := h'
    rw [P.part_eq_of_mem hs hi,P.part_eq_of_mem ht hj,show 2*(ε/8) = ε/4 by ring]
    exact ⟨hd,hu⟩
  obtain ⟨d₁,u₁⟩ := good _ _ g₁ h₁
  have H₂ := good _ _ g₂ h₂
  have H₃ := good _ _ g₃ h₃
  rw [← hc _ _ hx] at H₂
  rw [← hc _ _ hy,← hc _ _ hz] at H₃
  have hn (i : V) : 0 < (P.part i).card := card_pos.mpr ⟨i,P.mem_part (mem_univ _)⟩
  have hp : 0 < 1-2*(ε/8) := by linarith
  have k := G.triangle_counting' d₁ u₁ H₂.1 H₂.2 H₃.1 H₃.2
  have := hn x
  have := hn y
  have := hn z
  obtain ⟨⟨u,v,w⟩,hu⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) k))
  exact ⟨u,v,w,(mem_filter.mp hu).2⟩

theorem palette (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ B : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      ∃ (c : V → Fin B) (D : Finset (V × V)), (D.card:ℝ) ≤ 2*ε*(Fintype.card V:ℝ)^2 ∧
        Detects G c D := by
  let l := ⌈4/ε⌉₊
  let B := bound (ε/8) l
  refine ⟨B,?_⟩
  intro V _ G
  rcases le_total (Fintype.card V) l with h|h
  · obtain ⟨f⟩ : Nonempty (V ↪ Fin B) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact h.trans (le_bound ..))
    refine ⟨f,∅,by simp; positivity,?_⟩
    intro x y x' z y' z' hx hy hz g₁ g₂ g₃ _ _ _
    cases f.injective hx
    cases f.injective hy
    cases f.injective hz
    exact ⟨x,y,z,g₁,g₂,g₃⟩
  have : Nonempty V := Fintype.card_pos_iff.mp ((Nat.ceil_pos.mpr (by positivity : 0 < 4/ε)).trans_le h)
  obtain ⟨P,hP,hl,hB,hu⟩ := szemeredi_regularity G (by positivity : 0 < ε/8) h
  obtain ⟨f⟩ : Nonempty (↥P.parts ↪ Fin B) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact hB)
  let c (i : V) := f ⟨P.part i,P.part_mem.mpr (mem_univ _)⟩
  have hc (i j : V) (h : c i = c j) := congrArg Subtype.val (f.injective h)
  refine ⟨_,_,?_,detect G P hε he c hc⟩
  rw [ordered _ _ regularityReduced_le,← Nat.cast_pow]
  exact (regularityReduced_edges_card_aux hε hP hu ((Nat.le_ceil _).trans (Nat.cast_le.mpr hl))).le

end Corners.Regularity
