module

public import Shannon.AdmStencil

@[expose] public section

/-!
# Arithmetic for the carried pair of disjoint subsets

The two estimates must refer to the same coloring. The interpreter
stores them together and can exchange them as a unit.
-/
namespace Shannon.Adm.Partition
open Tensor AdmCircuit Linear Shannon.Adm.Partition.Tree

structure CutData (τ : Type) where
  left : Tr τ
  right : Four τ

def cutU (i : ℕ) := tri i (pair false 0 (leaf 4) (leaf 1)) (leaf 7) (leaf 10)
def cutW (i : ℕ) := pair true i (leaf 5) (leaf 3)
def cutR (i j : ℕ) :=
  tri i (pair true j (pair false 0 (leaf 4) (leaf 1)) (leaf 0)) (leaf 7) (leaf 10)

def cutLeaves (s : Layout) (c : CutData Linear) (i : ℕ) :=
  crossPrice s (vec c.left (splitIndex i).1) (c.right.vec (splitIndex i).2)

def CutData.run (c : CutData Linear) (s : Layout) (B : Bank Term) (t : Tree) :=
  t.run B.prices (cutLeaves s c)

def PreparedCut (V : Global adm) (y : ℕ → ℝ) (w : World) (s t : Layout) (c : CutData Linear) :=
  Paid V y w s 0 c.left.a ∧ Paid V y w s 1 c.left.b ∧ Paid V y w s 2 c.left.c ∧
  Paid V y w t 0 c.right.a ∧ Paid V y w t 2 c.right.c ∧ PaidSplit V y w t c.right.b c.right.d

variable {V : Global adm} {y : ℕ → ℝ} {w : World} {s t : Layout} {B : Bank Term} {c : CutData Linear}

lemma PreparedCut.read (h : PreparedCut V y w s t c) :
    ∃ (f : Four ℝ → Tr ℝ) (g : Four ℝ → Four ℝ),
      (∀ i, Represents y (cutLeaves s c i) (fun x => splitMass (f x) (g x) i)) ∧
      ∀ x, N4 x → InPieces V w.spans (w x) s t (f x) (g x) := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩,⟨d,hd,ed⟩,⟨p,hp,ep⟩,⟨q,hq,eq⟩,⟨r,u,hr,hu,er⟩⟩ := h
  let f x := Tr.mk (a x) (b x) (d x)
  let g x := Four.mk (p x) (r x) (q x) (u x)
  have l : Models3 y c.left f := ⟨ha,hb,hd⟩
  have k : Models4 y c.right g := ⟨hp,hr,hq,hu⟩
  exact ⟨f,g,fun _ => crossPrice_ok (l.vec _) (k.vec _),
    fun x hx => InPieces.of (ea x hx) (eb x hx) (ed x hx) (ep x hx) (eq x hx) (er x hx)⟩

lemma PreparedCut.pair (h : PreparedCut V y w s t c) (hy : Box y) (G : Good V y B)
    (d : s.Separate t) {T U : Tree} (ht : cutCheck T [1] = true) (hu : cutCheck U [3] = true) :
    PaidSplit V y w (s.combine t) (c.run s B T) (c.run s B U) := by
  obtain ⟨D,hD⟩ := G.choose
  obtain ⟨f,g,e,k⟩ := h.read
  exact ⟨_,_,hD.run hy e T,hD.run hy e U,
    fun x hx => (k x hx).pair d hD.honest ht hu⟩

lemma PreparedCut.plus (h : PreparedCut V y w s t c) (hy : Box y) (G : Good V y B)
    (d : s.Separate t) {T : Tree} (ht : cutCheck T [0,1] = true) :
    Paid V y w (s.combine t) 3 (c.run s B T) := by
  obtain ⟨D,hD⟩ := G.choose
  obtain ⟨f,g,e,k⟩ := h.read
  exact ⟨_,hD.run hy e T,fun x hx => (k x hx).plus d hD.honest ht⟩

end Shannon.Adm.Partition
