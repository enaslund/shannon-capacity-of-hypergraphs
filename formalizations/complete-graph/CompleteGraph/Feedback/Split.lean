module

public import CompleteGraph.ProfileProduct

@[expose] public section

/-!
# Checking large binary trees by projection

A weak triple of masks stays weak on every subset of the coordinates.
Group the lists by their last three bits. After testing the projected
triples we need to inspect only the surviving products of three groups.
-/

namespace Shannon.Complete.Profiles.Split
open Flower.Mask

def part (s : List ℕ) (i : ℕ) := s.filter fun x => x &&& 7 == i

def groups (s : List ℕ) := (s.map (· &&& 7)).eraseDups

def weak (x y z : ℕ) :=
  (x ||| y == y ||| z) && (y ||| z == z ||| x)

def direct (l r s : List ℕ) :=
  l.all fun x => r.all fun y => s.all fun z => !(weak x y z)

def apart (l r s : List ℕ) :=
  (groups l).all fun a =>
    (groups r).all fun b =>
      (groups s).all fun c =>
        !(weak a b c) || direct (part l a) (part r b) (part s c)

variable {l r s : List ℕ} {x y z : ℕ}

private lemma inside (hx : x ∈ l) : x ∈ part l (x &&& 7) := by simp [part,hx]

private lemma group (hx : x ∈ l) : x &&& 7 ∈ groups l := by
  simp only [groups,List.mem_eraseDups,List.mem_map]
  exact ⟨x,hx,rfl⟩

private lemma yes (h : Flower.Mask.Reads x y z) : weak x y z = true := by
  simp only [weak,Bool.and_eq_true,beq_iff_eq]
  exact h

theorem clear (h : apart l r s = true) :
    ∀ x ∈ l, ∀ y ∈ r, ∀ z ∈ s, ¬ Flower.Mask.Reads x y z := by
  intro x hx y hy z hz e
  simp only [apart,List.all_eq_true] at h
  have a := h _ (group hx) _ (group hy) _ (group hz)
  rw [yes (e.mask 7),Bool.not_true,Bool.false_or] at a
  simp only [direct,List.all_eq_true] at a
  have b := a _ (inside hx) _ (inside hy) _ (inside hz)
  simp [yes e] at b

def check : Tree → Bool
  | .row l => decide (Independent l)
  | .ord u v => check u && check v && apart u.masks v.masks v.masks
  | .add u v => check u && check v && apart u.masks v.masks v.masks &&
      apart v.masks u.masks u.masks
  | .signed u v w => check u && check v && check w &&
      apart v.masks u.masks u.masks && apart w.masks u.masks u.masks &&
      apart u.masks v.masks w.masks

theorem sound {t : Tree} (h : check t = true) : t.check = true := by
  induction t with
  | row => exact h
  | ord u v a b =>
    simp only [check,Tree.check,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨a h.1.1,b h.1.2⟩,clear h.2⟩
  | add u v a b =>
    simp only [check,Tree.check,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨a h.1.1.1,b h.1.1.2⟩,clear h.1.2,clear h.2⟩
  | signed u v w a b c =>
    simp only [check,Tree.check,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨a h.1.1.1.1.1,b h.1.1.1.1.2⟩,c h.1.1.1.2⟩,clear h.1.1.2,clear h.1.2,clear h.2⟩

theorem checked {p : Plan} (hs : p.axes.signs.length = 0)
    (ht : check p.tree = true) (he : same p.axes p.tree = true)
    (hb : ∀ x ∈ p.tree.masks, x < p.axes.count) : p.check = true := by
  simp only [Plan.check,Geometry.check,hs,ite_true,sound ht,he,Bool.and_eq_true,decide_eq_true_eq,true_and]
  exact hb

end Shannon.Complete.Profiles.Split
