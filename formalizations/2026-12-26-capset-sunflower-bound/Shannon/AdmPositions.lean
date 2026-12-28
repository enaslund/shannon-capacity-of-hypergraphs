module

public import Shannon.AdmRotation

@[expose] public section

/-!
# Combining disjoint sets of positions

Every price is attached to a finite set of positions. The estimates
for two classes of the same set may use unrelated decompositions. The
alphabet is fixed, but we pay for and test only the current positions.
-/
namespace Shannon.Adm.Partition

open Tensor Region Finset

abbrev Word := ℕ → Sign
abbrev Mask := Finset ℕ
abbrev Assignment := ℕ → Sign → ℝ

noncomputable def space (w : Assignment) (s : Mask) : Host Word :=
  ⟨fun x y z => ∀ i ∈ s, Ak 2 (x i) (y i) (z i),fun x => ∏ i ∈ s, w i (x i)⟩

def Respects {ι : Type} (s : Mask) (π : Word → ι) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → π x = π y

def vacant (s : Mask) (x : Word) : Prop := ∀ i ∈ s, x i = 0
instance (s : Mask) (x : Word) : Decidable (vacant s x) := by unfold vacant; infer_instance

def count (s : Mask) (x : Word) := (s.filter (fun i => x i = 2)).card

def colour (s : Mask) (x : Word) : Sign :=
  if vacant s x then 0 else if count s x % 2 = 1 then 2 else 1

def combine (p : Sign × Sign) : Sign :=
  if p = (0,0) then 0 else if (p.1 = 2) ≠ (p.2 = 2) then 2 else 1

variable {Ω : Graph}

variable {s t : Mask} {w : Assignment} {x y : Word} {V : Global Ω}

lemma colour_zero : colour s x = 0 ↔ vacant s x := by
  unfold colour
  split_ifs <;> simp [*]

lemma count_zero (h : vacant s x) : count s x = 0 := by
  have e : s.filter (fun i => x i = 2) = ∅ := by
    ext i
    simp only [mem_filter,notMem_empty,iff_false]
    rintro ⟨hi,t⟩
    rw [h i hi] at t
    contradiction
  simp [count,e]

lemma colour_two : colour s x = 2 ↔ count s x % 2 = 1 := by
  unfold colour
  by_cases h : vacant s x
  · simp [h,count_zero h]
  · split_ifs <;> simp_all

lemma colour_respects (s : Mask) : Respects s (colour s) := by
  intro x y h
  have e : vacant s x ↔ vacant s y := forall_congr' fun i =>
    forall_congr' fun hi => by rw [h i hi]
  have c : count s x = count s y := congrArg Finset.card (filter_congr (by
    intro i hi
    rw [h i hi]))
  simp only [colour,e,c]

lemma colour_union (h : Disjoint s t) (x : Word) :
    colour (s ∪ t) x = combine (colour s x,colour t x) := by
  have e : vacant (s ∪ t) x ↔ vacant s x ∧ vacant t x := by simp [vacant,or_imp,forall_and]
  have c : count (s ∪ t) x = count s x + count t x := by
    unfold count
    rw [filter_union,card_union_of_disjoint]
    exact h.mono (filter_subset ..) (filter_subset ..)
  have b : (count s x % 2 = 1 ↔ count t x % 2 = 1) ↔
      ¬(count s x + count t x) % 2 = 1 := by omega
  conv_lhs => unfold colour
  simp only [combine,e,c,Prod.mk.injEq,colour_zero,colour_two,ne_eq,eq_iff_iff,b,not_not]

lemma projects_colours {k : ℕ} {φ : Word → Fin (k+1)}
    (e : ∀ x, φ x = 0 ↔ vacant s x) (r : Respects s φ) :
    Projects (space w s) (Ak k) φ := by
  intro x y z H
  by_cases hx : φ x = 0
  · refine .inr (.inr (.inl ⟨hx,r y z ?_⟩))
    intro i hi
    have a := H i hi
    rw [(e x).mp hx i hi] at a
    simp [Ak] at a
    aesop
  by_cases hy : φ y = 0
  · refine .inr (.inr (.inr (.inl ⟨hy,r x z ?_⟩)))
    intro i hi
    have a := H i hi
    rw [(e y).mp hy i hi] at a
    simp [Ak] at a
    aesop
  by_cases hz : φ z = 0
  · refine .inr (.inr (.inr (.inr ⟨hz,r x y ?_⟩)))
    intro i hi
    have a := H i hi
    rw [(e z).mp hz i hi] at a
    simp [Ak] at a
    aesop
  exact .inr (.inl ⟨hx,hy,hz⟩)

lemma colour_project (w : Assignment) (s : Mask) : Projects (space w s) (Ak 2) (colour s) :=
  projects_colours (fun _ => colour_zero) (colour_respects s)

def sew (s : Mask) (x y : Word) : Word := fun i => if i ∈ s then x i else y i

lemma sewn_left {ι : Type} {π : Word → ι} (h : Respects s π) :
    π (sew s x y) = π x := h _ _ fun i hi => by simp [sew,hi]

lemma sewn_right {ι : Type} {π : Word → ι} (h : Respects t π) (d : Disjoint s t) :
    π (sew s x y) = π y :=
  h _ _ fun i hi => by simp [sew,disjoint_left.mp d.symm hi]

lemma sewn_can {p : Word × Word → Prop} {q : Word → Prop} {a : ℝ}
    (d : Disjoint s t) (h : Can V (cross (space w s) (space w t)) p a)
    (mem : ∀ x y, p (x,y) → q (sew s x y)) : Can V (space w (s∪t)) q a := by
  refine h.embed (fun z => sew s z.1 z.2) (fun _ => mem _ _) ?_ ?_
  · intro x y z _ _ _ e
    constructor
    · intro i hi
      simpa only [sew,ite_eq_left hi] using e i (mem_union_left _ hi)
    · intro i hi
      simpa only [sew,ite_eq_right (disjoint_left.mp d.symm hi)] using e i (mem_union_right _ hi)
  · intro x _
    simp only [space,cross,prod_union d]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [sew,hi]
    · exact prod_congr rfl fun i hi => by simp [sew,disjoint_left.mp d.symm hi]

lemma space_cost {r : ℕ → ℝ} (s : Mask)
    (h : ∀ i ∈ s, Costs V (ground Target.signed (w i)) (r i)) :
    Costs V (space w s) (∏ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact ⟨Binary.atom 1 zero_lt_one,(Binary.atom_price V _ _).le,fun _ => (),
      fun _ _ _ _ _ hi => False.elim (notMem_empty _ hi),fun _ => by
        simp [Binary.atom,Weighted.atom,space]⟩
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have e := (h i (mem_insert_self ..)).cross (ih fun j hj => h j (mem_insert_of_mem hj))
    refine e.map (fun x => (x i,x)) ?_ ?_
    · intro x y z H j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact H.1
      · exact H.2 j hj
    · intro x
      simp [space,cross,ground,prod_insert,hi]

end Shannon.Adm.Partition
