module

public import Shannon.AdmClasses

@[expose] public section

/-!
# Keeping the even class of a pair of signed blocks

One block grows while the other stays fixed. Alongside the three prices
of the growing block we keep a price for the joint even class. The
ordinary update follows by associativity. A rotated update uses three
groups of cells, one containing the entire previous joint class.
-/

noncomputable section
namespace Shannon.Adm.Partition
open Tensor Region

variable {α β γ : Type} {V : Global adm}
  {D : Host α} {E : Host β} {F : Host γ}
  {π : α → Sign} {ρ : β → Sign} {σ : γ → Sign}
  {x y z : Tr ℝ} {p q : ℝ}

def jointColour (π : α → Sign) (ρ : β → Sign) := combine ∘ Prod.map π ρ

def Joint (V : Global adm) (D : Host α) (E : Host β) (π : α → Sign) (ρ : β → Sign) (q : ℝ) :=
  Can V (cross D E) (fun u => jointColour π ρ u = 1) q

def evenCells : List (Sign × Sign) := [(1,0),(0,1),(1,1),(2,2)]

lemma joint_iff :
    Joint V D E π ρ q ↔ Covers V (cross D E) (Prod.map π ρ) evenCells q := by
  have e : ∀ i : Sign × Sign, combine i = 1 ↔ i ∈ evenCells := by decide
  simp only [Joint,jointColour,Function.comp_apply,e,Covers]

lemma Joint.le (h : Joint V D E π ρ q) (hp : 0 ≤ p) (hle : p ≤ q) :
    Joint V D E π ρ p := Can.le h hp hle

lemma Block.joint (h : Block V D π x) (k : Block V E ρ y) :
    Joint V D E π ρ (K V (x.b*y.a) (x.a*y.b) (x.b*y.b) (x.c*y.c)) :=
  joint_iff.mpr (quad_cover (h.rel.cross k.rel) (by decide)
    (h.single k 1 0) (h.single k 0 1) (h.single k 1 1) (h.single k 2 2))

def oddCost (V : Global adm) (x y : Tr ℝ) :=
  A V (x.a*y.c+x.c*y.a) (x.b*y.c) (x.c*y.b)

private lemma combine_rel (x y z : Sign × Sign) (h : column x y z) :
    Ak 2 (combine x) (combine y) (combine z) :=
  (show ∀ a b c, column a b c → Ak 2 (combine a) (combine b) (combine c)
    by decide +kernel) x y z h

lemma Joint.block (e : Joint V D E π ρ q) (h : Block V D π x) (k : Block V E ρ y)
    (hp : 0 ≤ p) (hle : p ≤ oddCost V x y) :
    Block V (cross D E) (jointColour π ρ) ⟨x.a*y.a,q,p⟩ := by
  have pr := h.rel.cross k.rel
  have g := tri_cover pr (by decide)
    (plus_cover pr (by decide) (h.single k 0 2) (h.single k 2 0))
    (h.single k 1 2) (h.single k 2 1)
  refine ⟨fun _ _ _ e => combine_rel _ _ _ (pr _ _ _ e),?_⟩
  intro i
  fin_cases i
  · refine Can.weaken (h.single k 0 0) ?_
    intro u hu
    rw [List.mem_singleton] at hu
    rw [jointColour,Function.comp_apply,hu]
    decide
  · exact Can.weaken e (fun _ hu => List.mem_singleton.mpr hu)
  · refine Can.weaken (Can.le g hp hle) ?_
    intro u hu
    simp only [List.mem_append,List.mem_singleton] at hu
    rcases hu with ((e|e)|e)|e <;> rw [jointColour,Function.comp_apply,e] <;> decide

/-- Reassociate after adding a factor on the right. -/
lemma Joint.commute (h : Joint V (cross D E) F (jointColour π ρ) σ q) :
    Joint V (cross D F) E (jointColour π σ) ρ q := by
  have e : ∀ a b c : Sign, combine (combine (a,b),c) = combine (combine (a,c),b) :=
    by decide
  refine Can.embed h (fun u => ((u.1.1,u.2),u.1.2)) ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c⟩ hu
    change combine (combine (π a,σ c),ρ b) = 1
    rw [e]
    exact hu
  · exact fun _ _ _ _ _ _ u => ⟨⟨u.1.1,u.2⟩,u.1.2⟩
  · exact fun _ _ => mul_right_comm _ _ _

def turnCost (V : Global adm) (x y z : Tr ℝ) (q : ℝ) :=
  A V (q*z.a + (x.a*y.a)*z.b)
    (A V ((x.c*y.a)*z.b) ((x.c*y.b)*z.b) ((x.b*y.c)*z.b))
    (A V ((x.a*y.c)*z.c + (x.b*y.a)*z.c) ((x.b*y.b)*z.c) ((x.c*y.c)*z.c))

private def turnCells : List ((Sign × Sign) × Sign) :=
  rect evenCells [0] ++ [((0,0),1),((2,0),1),((2,1),1),((1,2),1),
    ((0,2),2),((1,0),2),((1,1),2),((2,2),2)]

lemma Joint.turn (e : Joint V D E π ρ q) (h : Block V D π x) (k : Block V E ρ y)
    (g : Block V F σ z) :
    Joint V (cross D F) E (nextColour π σ) ρ (turnCost V x y z q) := by
  have pr := (h.rel.cross k.rel).cross g.rel
  have a := plus_cover pr (by decide +kernel)
    (rectangle (joint_iff.mp e) (g.cover 0)) (rectangle (h.single k 0 0) (g.cover 1))
  have b := tri_cover pr (by decide +kernel)
    (rectangle (h.single k 2 0) (g.cover 1)) (rectangle (h.single k 2 1) (g.cover 1))
    (rectangle (h.single k 1 2) (g.cover 1))
  have c := tri_cover pr (by decide +kernel)
    (plus_cover pr (by decide +kernel)
      (rectangle (h.single k 0 2) (g.cover 2)) (rectangle (h.single k 1 0) (g.cover 2)))
    (rectangle (h.single k 1 1) (g.cover 2)) (rectangle (h.single k 2 2) (g.cover 2))
  have j := tri_cover pr (by decide +kernel) a b c
  have i : ∀ v ∈ turnCells, combine (rotate (v.1.1,v.2),v.1.2) = 1 := by decide +kernel
  refine Can.embed j (fun u => ((u.1.1,u.2),u.1.2)) ?_ ?_ ?_
  · exact fun u hu => i _ hu
  · exact fun _ _ _ _ _ _ u => ⟨⟨u.1.1,u.2⟩,u.1.2⟩
  · exact fun _ _ => mul_right_comm _ _ _

end Shannon.Adm.Partition
