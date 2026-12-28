module

public import Shannon.AdmEven

@[expose] public section

/-!
# Improving a signed block and its joint price

In an ordinary merge we count the parity of the second sign. In a
rotated merge we count the parity of the first. The opposite choices
allow an estimate on the even class of two blocks to survive a change
to one of them. At every step only the three projected labels matter.
-/

namespace Shannon.Adm.Partition

open Tensor Region
open Shannon.Adm.Partition.Tree

def column : Weak (Sign × Sign) := together (Ak 2) (Ak 2)

instance (x y z : Sign × Sign) : Decidable (column x y z) := by unfold column; infer_instance

def rotate (w : Sign × Sign) : Sign :=
  if w = (0,0) then 0 else if (w.1 = 1) ≠ (w.2 = 1) then 1 else 2

/-- A weak triple through a zero projects to two equal remaining labels. -/
theorem rotate_rel (x y z : Sign × Sign) (h : column x y z) :
    Ak 2 (rotate x) (rotate y) (rotate z) := by
  have e (w : Sign × Sign) : rotate w = 0 ↔ w = (0,0) := by
    unfold rotate
    split_ifs <;> simp [*]
  have eq₁ (i j : Sign) (h : Ak 2 0 i j) : i = j := by simp [Ak] at h; aesop
  have eq₂ (i j : Sign) (h : Ak 2 i 0 j) : i = j := by simp [Ak] at h; aesop
  have eq₃ (i j : Sign) (h : Ak 2 i j 0) : i = j := by simp [Ak] at h; aesop
  by_cases hx : rotate x = 0
  · obtain rfl := (e x).mp hx
    exact .inr (.inr (.inl ⟨hx,congrArg _ (Prod.ext (eq₁ _ _ h.1) (eq₁ _ _ h.2))⟩))
  by_cases hy : rotate y = 0
  · obtain rfl := (e y).mp hy
    exact .inr (.inr (.inr (.inl ⟨hy,congrArg _ (Prod.ext (eq₂ _ _ h.1) (eq₂ _ _ h.2))⟩)))
  by_cases hz : rotate z = 0
  · obtain rfl := (e z).mp hz
    exact .inr (.inr (.inr (.inr ⟨hz,congrArg _ (Prod.ext (eq₃ _ _ h.1) (eq₃ _ _ h.2))⟩)))
  exact .inr (.inl ⟨hx,hy,hz⟩)

variable {Ω : Graph}

structure Block {α : Type} (V : Global Ω) (D : Host α) (π : α → Sign) (x : Tr ℝ) : Prop where
  rel : Projects D (Ak 2) π
  cover (i : Sign) : Covers V D π [i] (vec x i)

variable {α β : Type} {D : Host α} {E : Host β} {π : α → Sign} {ρ : β → Sign}
    {V : Global Ω} {x y : Tr ℝ}

lemma block_ground (V : Global Ω) (hx : Nonneg (vec x)) :
    Block V (ground Target.signed (vec x)) id x :=
  ⟨ground_project _ _,fun i => singleton V _ hx i⟩

lemma Block.single (h : Block V D π x) (k : Block V E ρ y) (i j : Sign) :
    Covers V (cross D E) (Prod.map π ρ) [(i,j)] (vec x i * vec y j) := by
  refine cross_can (h.cover i) (k.cover j) ?_
  intro a b ha hb
  simp only [List.mem_singleton] at ha hb
  simp [ha,hb]

def nextColour (π : α → Sign) (ρ : β → Sign) := rotate ∘ Prod.map π ρ

noncomputable def rotated (V : Global Ω) (x y : Tr ℝ) : Tr ℝ :=
  ⟨x.a*y.a,A V (x.b*y.a+x.a*y.b) (x.b*y.c) (x.c*y.b),
    K V (x.c*y.a) (x.a*y.c) (x.c*y.c) (x.b*y.b)⟩

lemma Block.rotate (h : Block V D π x) (k : Block V E ρ y) :
    Block V (cross D E) (nextColour π ρ) (rotated V x y) := by
  have pr := h.rel.cross k.rel
  have u := tri_cover pr (by decide)
    (plus_cover pr (by decide) (h.single k 1 0) (h.single k 0 1))
    (h.single k 1 2) (h.single k 2 1)
  have v := quad_cover pr (by decide)
    (h.single k 2 0) (h.single k 0 2) (h.single k 2 2) (h.single k 1 1)
  refine ⟨fun _ _ _ t => rotate_rel _ _ _ (pr _ _ _ t),?_⟩
  intro i
  fin_cases i
  · refine Can.weaken (h.single k 0 0) ?_
    intro s hs
    rw [List.mem_singleton] at hs
    rw [nextColour,Function.comp_apply,hs]
    decide
  · refine Can.weaken u ?_
    intro s hs
    simp only [List.mem_append,List.mem_singleton] at hs
    rcases hs with ((e|e)|e)|e <;> rw [nextColour,Function.comp_apply,e] <;> decide
  · refine Can.weaken v ?_
    intro s hs
    simp only [List.mem_append,List.mem_singleton] at hs
    rcases hs with ((e|e)|e)|e <;> rw [nextColour,Function.comp_apply,e] <;> decide

lemma Block.bound {a : ℝ} (h : Block V D π x) (hc : Costs V D a) :
    A V x.a x.b x.c ≤ a :=
  hc.bound (tri_cover h.rel (by decide) (h.cover 0) (h.cover 1) (h.cover 2))

end Shannon.Adm.Partition
