module

public import Shannon.SliceSupport

@[expose] public section

/-!
# Lifting the arms to weighted hosts

A layout only has to realize the two ordered coordinates and the six
trits, and act by translations of the first trit. Site counts and the
choice of a marked extension are separate from the ordered split.
-/

noncomputable section
namespace Shannon.Axial.Slice
open Tensor Target Region

structure Layout where
  grid : Graph
  down : grid.val.Letter → Letter
  project : ∀ x y z, grid.val.H x y z → weak (down x) (down y) (down z)
  act : Trit → grid.val.Letter → grid.val.Letter
  image : ∀ a x, down (act a x) = move a (down x)
  reflects : ∀ a x y z, grid.val.H (act a x) (act a y) (act a z) → grid.val.H x y z
  weight : ∀ a x, grid.val.mass (act a x) = grid.val.mass x

namespace Layout
variable (D : Layout) (V : Global cap)

def part (l : List ℕ) (x : D.grid.val.Letter) := present l (D.down x)

def On (l : List ℕ) := Has V (host D.grid) (D.part l)

def supports : Supports D.grid where
  part i d x := arm i d (D.down x)
  test := fun a b c h => exclude a b c (D.project _ _ _ h)

lemma shift {i : Role} {v : ℝ} (h : D.On V (labels i 0) v) (a : Shift) :
    Has V (host D.grid) (D.supports.part i a) v := by
  refine h.embed (D.act (total a)) ?_ (fun x y z _ _ _ => D.reflects _ x y z) ?_
  · rintro x ⟨s,hs,e⟩
    exact ⟨s,hs,by rw [D.image,e]⟩
  · intro x _
    simp only [host,D.weight]

lemma subset {l m : List ℕ} {x : D.grid.val.Letter}
    (h : D.part l x) (f : ∀ i ∈ l, i ∈ m) : D.part m x := by
  obtain ⟨s,hs,e⟩ := h
  obtain ⟨hi,hj⟩ := mem.mp hs
  exact ⟨s,mem.mpr ⟨f _ hi,hj⟩,e⟩

def Free (l : List ℕ) := ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, possible i j k = false

lemma only {l : List ℕ} (h : Free l) {r s t : Site}
    (hr : r ∈ sites l) (hs : s ∈ sites l) (ht : t ∈ sites l)
    (e : weak (letter r) (letter s) (letter t)) : r=s ∧ s=t := by
  obtain ⟨ir,ar⟩ := mem.mp hr
  obtain ⟨is',as'⟩ := mem.mp hs
  obtain ⟨it,at'⟩ := mem.mp ht
  exact (read ar as' at' e).resolve_left (by rw [h _ ir _ is' _ it]; decide)

theorem free_center : Free [0] := by unfold Free; decide
theorem free_ordinary (i : Role) : Free (ordinary i) := by
  revert i; unfold Free; decide +kernel
theorem free_marks (i : Role) : Free (marks i) := by revert i; unfold Free; decide

def sides (i : Role) : Fin 2 → List ℕ := ![ordinary i,marks i ++ [10]]

private theorem check : ∀ i : Role, i ≠ 0 → ∀ a b c : Fin 2,
    ∀ x ∈ sides i a, ∀ y ∈ sides i b, ∀ z ∈ sides i c,
      (possible x y z = true ∨ x = y ∧ y = z) → S2 a b c := by
  unfold S2
  decide +kernel

lemma combine {i : Role} (hi : i ≠ 0) {u m : ℝ}
    (a : D.On V (ordinary i) u) (b : D.On V (marks i ++ [10]) m) :
    D.On V (labels i 0) (S V u m) := by
  apply Region.node (G := D.grid) (P := fun j => D.part (sides i j)) ordered
  · intro j
    fin_cases j
    · exact a
    · exact b
  · intro j x h
    apply D.subset h
    fin_cases j <;> simp [sides,labels,hi] <;> grind
  rintro j k l x y z ⟨r,hr,er⟩ ⟨s,hs,es⟩ ⟨t,ht,et⟩ e
  obtain ⟨ir,ar⟩ := mem.mp hr
  obtain ⟨is',as'⟩ := mem.mp hs
  obtain ⟨it,at'⟩ := mem.mp ht
  apply check i hi j k l _ ir _ is' _ it
  exact (read ar as' at' (by rw [er,es,et]; exact D.project _ _ _ e)).imp_right
    (by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩)

theorem fit {u m : Role → ℝ} {c w : ℝ} (hw : V.val D.grid ≤ w) (h : D.On V [0] c)
    (p : ∀ i, D.On V (ordinary i) (u i)) (q : ∀ i, D.On V (marks i ++ [10]) (m i)) :
    Fit V w (fun i => if i = 0 then c else S V (u i) (m i)) := by
  refine ⟨D.grid,D.supports,fun i a => D.shift V ?_ a,hw⟩
  dsimp only
  split
  next hi => subst i; exact h
  next hi => exact D.combine V hi (p i) (q i)

end Layout
/-- Count equal-weight letters before evaluating their common price. -/
theorem tally {α ι : Type} [DecidableEq ι] [Fintype ι] (l : List α)
    (f : α → ι) (w : ι → ℝ) :
    (l.map fun x => w (f x)).sum = ∑ i, ((l.map f).count i : ℝ)*w i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons]
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simpa [ite_mul] using add_comm (w (f a)) (∑ i, ((l.map f).count i : ℝ)*w i)

def wide (i : Role) : Bool := i != 0 && i != 1 && i != 4

end Shannon.Axial.Slice
