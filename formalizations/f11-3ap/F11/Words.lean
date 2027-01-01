module

public import F11.Order
public import Mathlib.Algebra.Field.ZMod

/-!
# Values of sets of words

We use lists to split words at varying positions. A box is a product of
sets of digits. Its value is the product of the values of these sets.
-/

@[expose] public section
noncomputable section

namespace Shannon
open Tensor

def P11 : Weak (ZMod 11) := fun x y z => x + z = y + y

namespace F11

abbrev F := ZMod 11
abbrev Word := List F
abbrev Language := Finset Word
abbrev Box := List (Finset F)

def digit : Model F := ⟨P11, fun _ => rfl⟩
def target := digit.graph (fun _ => 1) ⟨0,one_pos⟩
abbrev Prices := Global target

/-- The same role order is used all the way down the lists. -/
def Each (H : Weak F) : Weak Word
  | [], [], [] => True
  | x :: xs, y :: ys, z :: zs => H x y z ∧ Each H xs ys zs
  | _, _, _ => False

abbrev AP := Each P11

def wordModel : Model Word := ⟨AP, by
  intro w
  induction w with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl,ih⟩⟩

lemma flip {x y z : Word} (h : AP x y z) : AP z y x := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [AP,Each]
  | cons a x ih =>
    cases y <;> cases z <;> simp only [AP,Each,P11] at h ⊢
    exact ⟨(add_comm _ _).trans h.1,ih h.2⟩

variable (V : Prices)
abbrev price := value V digit
abbrev size := value V wordModel

lemma exact_price : price V Finset.univ = capacity P11 := by
  unfold price value
  rw [Layer.cost_univ, digit.eq V ⟨0,one_pos⟩]
  exact V.exact_unweighted (by intro i; simp [target,Model.graph])

/-- Prepending a digit gives one more factor. -/
def prepend (s : Finset F) (t : Language) : Language := Finset.image₂ List.cons s t

@[simp] lemma size_prepend (s : Finset F) (t : Language) :
    size V (prepend s t) = price V s * size V t := by
  rw [← value_prod]
  refine le_antisymm (value_map V wordModel _ (fun x => (x.headD 0, x.tail)) ?_ ?_)
    (value_map V _ wordModel (fun x => x.1 :: x.2) ?_ (fun _ _ _ _ _ _ h => h))
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hx
    exact Finset.mem_product.mpr ⟨ha,hb⟩
  · intro x hx y hy z hz
    obtain ⟨_,_,_,_,rfl⟩ := Finset.mem_image₂.mp hx
    obtain ⟨_,_,_,_,rfl⟩ := Finset.mem_image₂.mp hy
    obtain ⟨_,_,_,_,rfl⟩ := Finset.mem_image₂.mp hz
    exact id
  · intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hx
    exact Finset.mem_image₂.mpr ⟨_,ha,_,hb,rfl⟩

def space : Box → Language
  | [] => {[]}
  | s :: ss => prepend s (space ss)

@[simp] lemma mem_space_cons {x : F} {xs : Word} {s : Finset F} {ss : Box} :
    x :: xs ∈ space (s :: ss) ↔ x ∈ s ∧ xs ∈ space ss := by
  simp [space,prepend,Finset.mem_image₂]

lemma space_cases {w : Word} {s : Finset F} {ss : Box} (h : w ∈ space (s :: ss)) :
    ∃ x ∈ s, ∃ xs ∈ space ss, x :: xs = w := Finset.mem_image₂.mp h

lemma space_mono {s t : Box} (h : List.Forall₂ (· ⊆ ·) s t) : space s ⊆ space t := by
  induction h with
  | nil => exact fun _ h => h
  | cons h _ ih =>
    intro _ hw
    obtain ⟨_,hi,_,ht,rfl⟩ := space_cases hw
    exact mem_space_cons.mpr ⟨h hi,ih ht⟩

@[simp] lemma size_space (s : Box) : size V (space s) = (s.map (price V)).prod := by
  induction s with
  | nil => simp [space,size]
  | cons a s ih => rw [space,size_prepend,ih,List.map_cons,List.prod_cons]

lemma size_le {s : Language} {n : ℕ} (h : ∀ w ∈ s, w.length = n) :
    size V s ≤ capacity P11 ^ n := by
  have mem (w : Word) : w ∈ space (List.replicate w.length Finset.univ) := by
    induction w with
    | nil => simp [space]
    | cons x w ih => simp [List.replicate_succ,ih]
  refine (value_mono V wordModel (t := space (List.replicate n Finset.univ))
    (fun w hw => by rw [← h w hw]; exact mem w)).trans_eq ?_
  change size V _ = _
  simp [size_space, exact_price]

variable {α : Type} (f : α → Language)

/-- `extra` lists possible later blocks outside this part of the order.
One endpoint may be tied with the midpoint. By exchanging the endpoints
we may require that the last one is strictly later. -/
def Safe (l extra : List α) : Prop :=
  ∀ ⦃b r⦄, b :: r <:+ l → ∀ a ∈ b :: (r ++ extra), ∀ c ∈ r ++ extra,
    ∀ x ∈ f a, ∀ y ∈ f b, ∀ z ∈ f c, ¬AP x y z

def cover : List α → Language
  | [] => ∅
  | b :: r => f b ∪ cover r

@[simp] lemma mem_cover {l : List α} {w : Word} :
    w ∈ cover f l ↔ ∃ a ∈ l, w ∈ f a := by
  induction l with
  | nil => simp [cover]
  | cons a l ih => simp [cover,ih]

lemma ordered_sum {l : List α} (h : Safe f l []) :
    (l.map fun a => size V (f a)).sum ≤ size V (cover f l) := by
  induction l with
  | nil => exact value_nonneg _ _ _
  | cons b l ih =>
    have tail : Safe f l [] :=
      fun _ _ hr => h (hr.trans (List.suffix_cons _ _))
    rw [List.map_cons,List.sum_cons,cover]
    refine (add_le_add le_rfl (ih tail)).trans (value_union V wordModel _ _ ?_
      (fun _ _ _ => flip))
    intro x hx y hy z hz
    obtain ⟨a,ha,hx⟩ := (mem_cover f (l := b :: l)).mp hx
    obtain ⟨c,hc,hz⟩ := (mem_cover f).mp hz
    exact h (List.suffix_refl _) a (by simpa using ha) c (by simpa using hc) x hx y hy z hz

end F11
end Shannon
