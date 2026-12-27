module

public import Shannon.AdmClasses
public import Shannon.AdmEven

@[expose] public section

/-!
# Two disjoint subregions of the even class

A pair of estimates is valid if one coloring realizes them both.
Carrying the pair as a unit allows different estimates on its two
pieces while preserving disjointness at every subsequent use.
-/
namespace Shannon.Adm.Partition

open Region Tensor
open Shannon.Adm.Partition.Tree

def collapse : Corner → Sign := ![0,1,2,1]
def firstSplit : Sign → Corner := ![0,1,2]
def exchange : Corner → Corner := ![0,3,2,1]

def divide (p : Sign × Corner) : Corner :=
  if p = (0,3) ∨ p = (1,1) then 3 else firstSplit (combine (p.1,collapse p.2))

theorem divide_collapse : ∀ x y, collapse (divide (x,y)) = combine (x,collapse y) := by decide

def Aligned (s : Mask) (π : Word → Corner) :=
  Respects s π ∧ ∀ x, collapse (π x) = colour s x

def Divided (V : Global adm) (w : Assignment) (s : Mask) (a b : ℝ) :=
  ∃ π, Aligned s π ∧ Covers V (space w s) π [1] a ∧ Covers V (space w s) π [3] b

variable {s t : Mask} {π : Word → Corner} {V : Global adm} {w : Assignment}
    {a b c d : ℝ} {x : Tr ℝ} {y : Four ℝ}

lemma Aligned.projection (h : Aligned s π) (w : Assignment) :
    Projects (space w s) (Ak 3) π := by
  refine projects_colours (fun u => ?_) h.1
  rw [← colour_zero,← h.2]
  exact (by decide : ∀ i, i = 0 ↔ collapse i = 0) _

lemma Aligned.swap (h : Aligned s π) : Aligned s (exchange ∘ π) :=
  ⟨fun _ _ e => congrArg exchange (h.1 _ _ e), fun u =>
    ((by decide : ∀ i, collapse (exchange i) = collapse i) _).trans (h.2 u)⟩

lemma Aligned.next (h : Aligned t π) (e : Disjoint s t) :
    Aligned (s∪t) (fun u => divide (colour s u,π u)) := by
  constructor
  · intro x y hxy
    dsimp only
    rw [colour_respects s x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
      h.1 x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]
  · intro u
    rw [divide_collapse,h.2,colour_union e]

lemma Divided.swap (h : Divided V w s a b) : Divided V w s b a := by
  obtain ⟨π,e,u,v⟩ := h
  refine ⟨_,e.swap,Can.weaken v ?_,Can.weaken u ?_⟩
  · intro x hx
    rw [List.mem_singleton] at hx ⊢
    rw [Function.comp_apply,hx]
    rfl
  · intro x hx
    rw [List.mem_singleton] at hx ⊢
    rw [Function.comp_apply,hx]
    rfl

lemma Divided.forget (h : Divided V w s a b) : Class V w s 1 a := by
  obtain ⟨π,e,u,_⟩ := h
  refine Can.weaken u ?_
  intro x hx
  rw [← e.2,List.mem_singleton.mp hx]
  decide

lemma start_divided (h : Class V w s 1 a) : Divided V w s a 0 := by
  refine ⟨firstSplit ∘ colour s,⟨fun _ _ e => congrArg firstSplit (colour_respects s _ _ e),
    fun u => (by decide : ∀ i, collapse (firstSplit i) = i) _⟩, Can.weaken h ?_,Can.zero⟩
  intro u hu
  rw [Function.comp_apply,List.mem_singleton.mp hu]
  decide

def Split (V : Global adm) (w : Assignment) (s : Mask) (y : Four ℝ) :=
  Class V w s 0 y.a ∧ Class V w s 2 y.c ∧ Divided V w s y.b y.d

lemma Split.read (h : Split V w t y) :
    ∃ π, Aligned t π ∧ ∀ i, Covers V (space w t) π [i] (y.vec i) := by
  obtain ⟨a,c,π,e,u,v⟩ := h
  refine ⟨π,e,?_⟩
  intro i
  fin_cases i
  · refine Can.weaken a ?_
    intro x hx
    have k : π x = 0 := (by decide : ∀ j, collapse j = 0 → j = 0) _
      ((e.2 _).trans (List.mem_singleton.mp hx))
    exact List.mem_singleton.mpr k
  · exact u
  · refine Can.weaken c ?_
    intro x hx
    have k : π x = 2 := (by decide : ∀ j, collapse j = 2 → j = 2) _
      ((e.2 _).trans (List.mem_singleton.mp hx))
    exact List.mem_singleton.mpr k
  · exact v

def splitIndex (i : ℕ) : Sign × Corner := (Fin.ofNat 3 (i/4),Fin.ofNat 4 i)
def splitLabels (i : ℕ) := [splitIndex i]
noncomputable def splitMass (x : Tr ℝ) (y : Four ℝ) (i : ℕ) :=
  vec x (splitIndex i).1 * y.vec (splitIndex i).2

def cutCheck (t : Tree) (v : List Corner) :=
  t.check splitLabels (together (Ak 2) (Ak 3)) &&
  decide (∀ p ∈ t.labels splitLabels, divide p ∈ v)

lemma cut_cover {P : Prices ℝ} {T : Tree} {v : List Corner}
    (d : Disjoint s t) (hP : Honest V P) (hx : Block V (space w s) (colour s) x)
    (hp : Aligned t π) (hy : ∀ i, Covers V (space w t) π [i] (y.vec i))
    (h : cutCheck T v = true) :
    Covers V (space w (s∪t)) (fun u => divide (colour s u,π u)) v
      (T.run P (splitMass x y)) := by
  simp only [cutCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have pr := hx.rel.cross (hp.projection w)
  have hg (i : ℕ) : Covers V (cross (space w s) (space w t)) (Prod.map (colour s) π)
      (splitLabels i) (splitMass x y i) :=
    rectangle (hx.cover (splitIndex i).1) (hy (splitIndex i).2)
  have he := Tree.sound _ _ hP pr hg T h.1
  refine sewn_can d he ?_
  intro a b g
  dsimp only
  rw [sewn_left (colour_respects s),sewn_right hp.1 d]
  exact h.2 _ g

theorem pair_cut {P : Prices ℝ} {T U : Tree}
    (d : Disjoint s t) (hP : Honest V P) (hx : Block V (space w s) (colour s) x)
    (hy : Split V w t y) (h : cutCheck T [1] = true) (k : cutCheck U [3] = true) :
    Divided V w (s∪t) (T.run P (splitMass x y)) (U.run P (splitMass x y)) := by
  obtain ⟨π,hp,p⟩ := hy.read
  exact ⟨_,hp.next d,cut_cover d hP hx hp p h,cut_cover d hP hx hp p k⟩

theorem with_zero {P : Prices ℝ} {T : Tree}
    (d : Disjoint s t) (hP : Honest V P) (hx : Block V (space w s) (colour s) x)
    (hy : Split V w t y) (h : cutCheck T [0,1] = true) :
    Class V w (s∪t) 3 (T.run P (splitMass x y)) := by
  obtain ⟨π,hp,p⟩ := hy.read
  refine Can.weaken (cut_cover d hP hx hp p h) ?_
  intro x hx
  rw [← (hp.next d).2 x]
  exact (by decide : ∀ i, i ∈ [(0 : Corner),1] → collapse i ∈ part 3) _ hx

end Shannon.Adm.Partition
