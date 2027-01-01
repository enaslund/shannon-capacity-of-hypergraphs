module

public import F11.Words

/-!
# The nested parameter orders

Each short template has one distinguished digit. It is either fixed, or
drawn from a phase of the smaller order. The digit may be reflected.
The other free digits of the smaller order follow the entire template.
The phase at digit 2 never recurses, so we write it as a fixed digit.
-/

@[expose] public section
namespace Shannon.F11

/-- Input alphabets and the digits used in ordinary template positions. -/
def digits : ℕ → List F
  | 11 => [0,1,2,3,4,5,7]
  | 12 => [0,1,2,3,4,5,6,7]
  | 13 => [0,1,2,3,4,5,6]
  | x => [x]

def alphabet (i : ℕ) : Finset F := (digits i).toFinset

abbrev A := alphabet 13
abbrev B := alphabet 11
abbrev D := alphabet 12

namespace Sites

inductive Source
  | fix (d : ℕ)
  | v0 | v1 | v4
  deriving DecidableEq

open Source

def front : Source → List F
  | fix x => [x]
  | v0 => [0,5,6]
  | v1 => [1]
  | v4 => [4]

structure Frame where
  before : Option ℕ
  reflect : Bool
  after : List ℕ
  deriving DecidableEq

abbrev Entry := Source × Frame
abbrev Cell := F × Box

def axes (c : Cell) : Box := {c.1} :: c.2
abbrev points (c : Cell) := space (axes c)

def turn (r : Bool) (x : F) : F := if r then 6-x else x

def insertAt (t : Frame) (a : Cell) : Cell :=
  let x := turn t.reflect a.1
  let w := t.after.map alphabet ++ a.2
  match t.before with
  | none => (x,w)
  | some y => (y,{x} :: w)

/-- One list of cells for each of the three recursive phases. -/
structure Layers where
  depth : ℕ
  zero : List Cell
  one : List Cell
  four : List Cell

def pad (m : ℕ) : Box := List.replicate m B

def Layers.get (p : Layers) : Source → List Cell
  | fix x => [(x,pad p.depth)]
  | v0 => p.zero
  | v1 => p.one
  | v4 => p.four

def Layers.later (p : Layers) : Source → List Cell
  | v0 => p.one ++ p.four
  | _ => []

def Layers.expand (p : Layers) (l : List Entry) : List Cell :=
  l.flatMap fun e => (p.get e.1).map (insertAt e.2)

abbrev Fits (s t : Box) := List.Forall₂ (· ⊆ ·) s t

structure Valid (p : Layers) : Prop where
  fits : ∀ s, ∀ a ∈ p.get s, Fits (axes a) ((front s).toFinset :: pad p.depth)
  safe : ∀ s, Safe points (p.get s) (p.later s)

/-- The possible digits before recursing. -/
def view (e : Entry) : List (List F) :=
  (e.2.before.toList.map fun x : ℕ => [(x : F)]) ++
    (front e.1).map (turn e.2.reflect) :: e.2.after.map digits

def box (w : List (List F)) : Box := w.map List.toFinset

def follows (b c : Entry) : Prop :=
  b.2 = c.2 ∧ b.1 = v0 ∧ (c.1 = v1 ∨ c.1 = v4)
instance (b c : Entry) : Decidable (follows b c) := by unfold follows; infer_instance

/-- If a projected progression survives, each strictly later endpoint
belongs to a later phase at the same site as the midpoint. -/
def Test (l extra : List Entry) : Prop :=
  ∀ ⦃b r⦄, b :: r <:+ l → ∀ a ∈ b :: (r ++ extra), ∀ c ∈ r ++ extra,
    ∀ {t : Box} {x y z : Word},
    x ∈ space (box (view a) ++ t) → y ∈ space (box (view b) ++ t) →
    z ∈ space (box (view c) ++ t) → AP x y z → follows b c

variable {p : Layers}

lemma projected (hp : Valid p) (e : Entry) {a : Cell} (ha : a ∈ p.get e.1) :
    Fits (axes (insertAt e.2 a)) (box (view e) ++ pad p.depth) := by
  obtain ⟨h₁,h₂⟩ := List.forall₂_cons.mp (hp.fits _ _ ha)
  have h : {turn e.2.reflect a.1} ⊆ ((front e.1).map (turn e.2.reflect)).toFinset :=
    Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,List.mem_toFinset.mp (h₁ (Finset.mem_singleton_self _)),rfl⟩))
  have ht : Fits (e.2.after.map alphabet ++ a.2) (e.2.after.map alphabet ++ pad p.depth) :=
    List.rel_append (List.forall₂_refl _) h₂
  cases he : e.2.before <;>
    simp only [insertAt,he,axes,view,box,Option.toList,List.map_cons,List.map_nil,
      List.nil_append,List.cons_append,List.map_map,List.toFinset_cons,List.toFinset_nil,
      List.forall₂_cons]
  · exact ⟨h,ht⟩
  · exact ⟨by simp,h,ht⟩

private lemma skip (s : Box) {u v w : Box} {x y z : Word}
    (hx : x ∈ space (s ++ u)) (hy : y ∈ space (s ++ v)) (hz : z ∈ space (s ++ w))
    (h : AP x y z) : ∃ a ∈ space u, ∃ b ∈ space v, ∃ c ∈ space w, AP a b c := by
  induction s generalizing x y z with
  | nil => exact ⟨_,hx,_,hy,_,hz,h⟩
  | cons _ _ ih =>
    obtain ⟨_,_,_,hx',rfl⟩ := space_cases hx
    obtain ⟨_,_,_,hy',rfl⟩ := space_cases hy
    obtain ⟨_,_,_,hz',rfl⟩ := space_cases hz
    exact ih hx' hy' hz' h.2

/-- Delete all common template positions and undo the reflection. -/
private lemma read (t : Frame) {a b c : Cell} {x y z : Word}
    (hx : x ∈ points (insertAt t a)) (hy : y ∈ points (insertAt t b))
    (hz : z ∈ points (insertAt t c)) (h : AP x y z) :
    ∃ u ∈ points a, ∃ v ∈ points b, ∃ w ∈ points c, AP u v w := by
  obtain ⟨x',hx',y',hy',z',hz',h'⟩ :=
    skip (t.before.toList.map fun i : ℕ => {(i : F)})
      (u := {turn t.reflect a.1} :: (t.after.map alphabet ++ a.2))
      (v := {turn t.reflect b.1} :: (t.after.map alphabet ++ b.2))
      (w := {turn t.reflect c.1} :: (t.after.map alphabet ++ c.2))
      (x := x) (y := y) (z := z) (by cases h : t.before <;> simpa [h,points,axes,insertAt] using hx)
      (by cases h : t.before <;> simpa [h,points,axes,insertAt] using hy)
      (by cases h : t.before <;> simpa [h,points,axes,insertAt] using hz) h
  obtain ⟨_,ex,_,hu,rfl⟩ := space_cases hx'
  obtain ⟨_,ey,_,hv,rfl⟩ := space_cases hy'
  obtain ⟨_,ez,_,hw,rfl⟩ := space_cases hz'
  rw [Finset.mem_singleton.mp ex,Finset.mem_singleton.mp ey,Finset.mem_singleton.mp ez] at h'
  obtain ⟨u,hu,v,hv,w,hw,ht⟩ := skip _ hu hv hw h'.2
  refine ⟨a.1 :: u,mem_space_cons.mpr ⟨by simp,hu⟩,b.1 :: v,mem_space_cons.mpr ⟨by simp,hv⟩,
    c.1 :: w,mem_space_cons.mpr ⟨by simp,hw⟩,?_,ht⟩
  have hd := h'.1
  cases hr : t.reflect
  · simpa [turn,hr] using hd
  · simp only [turn,hr,ite_true,P11] at hd ⊢
    linear_combination -hd

private lemma split_tail {α : Type} {b : α} {r l s : List α}
    (h : b :: r <:+ l ++ s) :
    (∃ t, b :: t <:+ l ∧ r = t ++ s) ∨ b :: r <:+ s := by
  induction l with
  | nil => exact .inr h
  | cons a l ih =>
    rcases List.suffix_cons_iff.mp h with e | h
    · cases e
      exact .inl ⟨_,List.suffix_rfl,rfl⟩
    · rcases ih h with ⟨t,ht,rfl⟩ | he
      · exact .inl ⟨t,List.suffix_cons_iff.mpr (.inr ht),rfl⟩
      · exact .inr he

private lemma expand_tail {l : List Entry} {d : Cell} {s : List Cell}
    (h : d :: s <:+ p.expand l) :
    ∃ b r u t, b :: r <:+ l ∧ u :: t <:+ p.get b.1 ∧
      insertAt b.2 u = d ∧ t.map (insertAt b.2) ++ p.expand r = s := by
  induction l with
  | nil => simp [Layers.expand] at h
  | cons b l ih =>
    rw [Layers.expand,List.flatMap_cons] at h
    rcases split_tail h with ⟨t,⟨a,ha⟩,rfl⟩ | h
    · obtain ⟨s,u,he,_,hu⟩ := List.map_eq_append_iff.mp ha.symm
      obtain ⟨v,w,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hu
      exact ⟨b,l,v,w,List.suffix_rfl,⟨s,he.symm⟩,rfl,rfl⟩
    · obtain ⟨e,r,u,t,he,ht,rfl,rfl⟩ := ih h
      exact ⟨e,r,u,t,List.suffix_cons_iff.mpr (.inr he),ht,rfl,rfl⟩

private lemma recover (hp : Valid p) {b : Entry} {r : List Entry}
    (test : ∀ a ∈ b :: r, ∀ c ∈ r, ∀ {t : Box} {x y z : Word},
      x ∈ space (box (view a) ++ t) → y ∈ space (box (view b) ++ t) →
      z ∈ space (box (view c) ++ t) → AP x y z → follows b c)
    {d u f : Cell} (hd : d ∈ p.expand (b :: r)) (hu : u ∈ p.get b.1)
    (hf : f ∈ p.expand r) {x y z : Word}
    (hx : x ∈ points d) (hy : y ∈ points (insertAt b.2 u)) (hz : z ∈ points f)
    (h : AP x y z) : f ∈ (p.later b.1).map (insertAt b.2) := by
  obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
  obtain ⟨c,hc,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
  obtain ⟨ht,hs,hc⟩ := test a ha c hc (space_mono (projected hp _ hv) hx)
    (space_mono (projected hp _ hu) hy) (space_mono (projected hp _ hw) hz) h
  rw [ht,hs]
  refine List.mem_map.mpr ⟨w,?_,rfl⟩
  rcases hc with e | e <;> rw [e] at hw
  · exact List.mem_append_left _ hw
  · exact List.mem_append_right _ hw

/-- A projected test on the short template lifts to the full order. -/
theorem expand_safe (hp : Valid p) {l extra : List Entry} (ht : Test l extra) :
    Safe points (p.expand l) (p.expand extra) := by
  intro d s h
  obtain ⟨b,r,u,t,hb,hu,rfl,rfl⟩ := expand_tail h
  have hh : p.expand r ++ p.expand extra = p.expand (r ++ extra) :=
    (List.flatMap_append).symm
  rw [List.append_assoc,hh]
  intro e he f hf x hx y hy z hz h
  have inside' : insertAt b.2 u :: (t.map (insertAt b.2) ++ p.expand (r ++ extra))
      ⊆ p.expand (b :: (r ++ extra)) := by
    obtain ⟨a,ha⟩ := hu.map (insertAt b.2)
    unfold Layers.expand
    rw [List.flatMap_cons,← ha,List.append_assoc]
    exact (List.suffix_append _ _).subset
  have inside := inside' (List.mem_cons_of_mem _ hf)
  have h₀ := hu.mem List.mem_cons_self
  have he' : e ∈ insertAt b.2 u :: (t ++ p.later b.1).map (insertAt b.2) := by
    rw [List.map_append]
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      rcases List.mem_append.mp he with hi | ho
      · exact List.mem_append_left _ hi
      · exact List.mem_append_right _ (recover hp (ht hb) inside h₀ ho hz hy hx (flip h))
  have hf' : f ∈ (t ++ p.later b.1).map (insertAt b.2) := by
    rw [List.map_append]
    rcases List.mem_append.mp hf with hi | ho
    · exact List.mem_append_left _ hi
    · exact List.mem_append_right _ (recover hp (ht hb) (inside' he) h₀ ho hx hy hz h)
  rw [← List.map_cons] at he'
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he'
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf'
  obtain ⟨_,ha',_,hb',_,hc',h'⟩ := read _ hx hy hz h
  exact hp.safe _ hu _ ha _ hc _ ha' _ hb' _ hc' h'

end Sites
end Shannon.F11
