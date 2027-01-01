module

public import Shannon.AxialIteration
public import Shannon.SliceWords
public import Shannon.RegionNode

@[expose] public section

/-!
# The two projected arms

Both translation parameters act on the first trit. One translation
suffices for a large arm. A small arm avoids both translations.
The same support calculation will apply before and after projection.
-/

noncomputable section
namespace Shannon.Axial.Slice
open Tensor Target Ternary

abbrev Site := ℕ × Word
abbrev Letter := Fin 2 × Fin 2 × (Fin 6 → Trit)

def weak (x y z : Letter) : Prop :=
  S2 x.1 y.1 z.1 ∧ S2 x.2.1 y.2.1 z.2.1 ∧ ∀ j, C3 (x.2.2 j) (y.2.2 j) (z.2.2 j)

def letter (s : Site) : Letter := (bit s.1, bit (s.1 / 2), Base.point s.2)

def sites (l : List ℕ) : List Site :=
  rows.flatMap fun r => if r.1 / 4 ∈ l then r.2.map (Prod.mk r.1) else []

def Listed (x : Site) := ∃ l, (x.1, l) ∈ rows ∧ x.2 ∈ l

theorem mem {x : Site} {l : List ℕ} : x ∈ sites l ↔ x.1 / 4 ∈ l ∧ Listed x := by
  simp only [sites, List.mem_flatMap]
  constructor
  · rintro ⟨⟨i, w⟩, hi, h⟩
    split at h
    next u =>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact ⟨u, w, hi, ha⟩
    · simp at h
  · rintro ⟨hi, w, hw, hx⟩
    exact ⟨(x.1, w), hw, by rw [ite_eq_left hi]; exact List.mem_map.mpr ⟨x.2, hx, rfl⟩⟩

def possible (i j k : ℕ) : Bool := crosses i j k || crosses j i k

theorem read {x y z : Site} (hx : Listed x) (hy : Listed y) (hz : Listed z)
    (h : weak (letter x) (letter y) (letter z)) :
    possible (x.1 / 4) (y.1 / 4) (z.1 / 4) = true ∨ (x = y ∧ y = z) := by
  obtain ⟨a, ha, xa⟩ := hx
  obtain ⟨b, hb, yb⟩ := hy
  obtain ⟨c, hc, zc⟩ := hz
  have e := WordCheck.check form pairs _ _ _ _ _ _ ha hb hc _ _ _ xa yb zc (by
    intro i
    refine Fin.lastCases ?_ h.2.2 i
    rw [show Fin.last 6 = 6 from rfl, pad _ ha _ xa, pad _ hb _ yb, pad _ hc _ zc]
    exact C3_diag _)
  exact e.imp (table h.1 h.2.1) fun ⟨u, v, r, s⟩ => ⟨Prod.ext u r, Prod.ext v s⟩

def ordinary (i : Role) := [if left i then 3 else 4, 5] ++
  if i = 2 ∨ i = 5 then [6] else if i = 3 ∨ i = 6 then [7] else []

def marks (i : Role) : List ℕ := [if left i then 8 else 9]

def labels (i : Role) (a : Trit) : List ℕ :=
  if i = 0 then [a.val] else ordinary i ++ marks i ++ [10]

def move (a : Trit) (x : Letter) : Letter :=
  (x.1, x.2.1, fun j => if j = 0 then x.2.2 j + a else x.2.2 j)

def total (d : Shift) := d.1 + d.2

def present (l : List ℕ) (x : Letter) := ∃ s ∈ sites l, letter s = x

def arm (i : Role) (d : Shift) (x : Letter) :=
  ∃ s ∈ sites (labels i 0), move (total d) (letter s) = x

private lemma relocate {x y z : Letter} {a b c d e f : Trit} (eq : a + b + c = d + e + f)
    (h : weak (move d x) (move e y) (move f z)) :
    weak (move a x) (move b y) (move c z) := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  have k := h.2.2 i
  simp only [move, C3] at k ⊢
  split_ifs at k ⊢
  · convert k using 1
    calc
      _ = x.2.2 i + y.2.2 i + z.2.2 i + (a + b + c) := by abel
      _ = _ := by rw [eq]; abel
  · exact k

private theorem centers : ∀ a : Trit, ∀ x ∈ sites [0], ∃ y ∈ sites [a.val],
    (letter y).1 = (letter x).1 ∧ (letter y).2.1 = (letter x).2.1 ∧
    ∀ j, (letter y).2.2 j = (move a (letter x)).2.2 j := by decide +kernel

private lemma locate {x : Site} {i : Role} {a : Trit} (hx : x ∈ sites (labels i 0))
    (hi : i = 0 ∨ a = 0) : present (labels i a) (move a (letter x)) := by
  rcases hi with rfl|rfl
  · obtain ⟨y, hy, e, f, g⟩ := centers a x hx
    exact ⟨y, hy, Prod.ext e (Prod.ext f (funext g))⟩
  exact ⟨x, hx, Prod.ext rfl (Prod.ext rfl (by funext j; simp [move]))⟩

private theorem exclusions : ∀ i j k d, allow i j k d = false →
    ∃ a b c : Trit, (i = 0 ∨ a = 0) ∧ (j = 0 ∨ b = 0) ∧ (k = 0 ∨ c = 0) ∧
      a + b + c = total d ∧ ∀ u ∈ labels i a, ∀ v ∈ labels j b, ∀ w ∈ labels k c,
        possible u v w = false ∧ ¬(u = v ∧ v = w) := by
  simp only [Prod.forall]
  decide +kernel

theorem exclude {i j k : Role} {a b c : Shift} {x y z : Letter}
    (hx : arm i a x) (hy : arm j b y) (hz : arm k c z) (h : weak x y z) :
    allow i j k (a + b + c) = true := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, rfl⟩ := hz
  by_contra! bad
  obtain ⟨d, e, f, hx', hy', hz', he, ban⟩ := exclusions _ _ _ _ (by simpa using bad)
  obtain ⟨r, hr, er⟩ := locate hx hx'
  obtain ⟨s, hs, es⟩ := locate hy hy'
  obtain ⟨t, ht, et⟩ := locate hz hz'
  obtain ⟨ar, br⟩ := mem.mp hr
  obtain ⟨as', bs⟩ := mem.mp hs
  obtain ⟨at', bt⟩ := mem.mp ht
  have q := read br bs bt (by
    rw [er, es, et]
    exact relocate (he.trans (by simp [total]; abel)) h)
  obtain ⟨no, ne⟩ := ban _ ar _ as' _ at'
  exact ne (by
    rcases q with p|⟨rfl, rfl⟩
    · simp [no] at p
    exact ⟨rfl, rfl⟩)

end Shannon.Axial.Slice

/-!
## Lifting the arms to weighted hosts

A layout only has to realize the two ordered coordinates and the six
trits, and act by translations of the first trit. Site counts and the
choice of a marked extension are separate from the ordered split.
-/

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
  · rintro x ⟨s, hs, e⟩
    exact ⟨s, hs, by rw [D.image, e]⟩
  · intro x _
    simp only [host, D.weight]

lemma subset {l m : List ℕ} {x : D.grid.val.Letter}
    (h : D.part l x) (f : ∀ i ∈ l, i ∈ m) : D.part m x := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨hi, hj⟩ := mem.mp hs
  exact ⟨s, mem.mpr ⟨f _ hi, hj⟩, e⟩

def Free (l : List ℕ) := ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, possible i j k = false

lemma only {l : List ℕ} (h : Free l) {r s t : Site}
    (hr : r ∈ sites l) (hs : s ∈ sites l) (ht : t ∈ sites l)
    (e : weak (letter r) (letter s) (letter t)) : r = s ∧ s = t := by
  obtain ⟨ir, ar⟩ := mem.mp hr
  obtain ⟨is', as'⟩ := mem.mp hs
  obtain ⟨it, at'⟩ := mem.mp ht
  exact (read ar as' at' e).resolve_left (by rw [h _ ir _ is' _ it]; decide)

theorem free_center : Free [0] := by unfold Free; decide
theorem free_ordinary (i : Role) : Free (ordinary i) := by
  revert i; unfold Free; decide +kernel
theorem free_marks (i : Role) : Free (marks i) := by revert i; unfold Free; decide

def sides (i : Role) : Fin 2 → List ℕ := ![ordinary i, marks i ++ [10]]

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
    fin_cases j <;> simp [sides, labels, hi] <;> grind
  rintro j k l x y z ⟨r, hr, er⟩ ⟨s, hs, es⟩ ⟨t, ht, et⟩ e
  obtain ⟨ir, ar⟩ := mem.mp hr
  obtain ⟨is', as'⟩ := mem.mp hs
  obtain ⟨it, at'⟩ := mem.mp ht
  apply check i hi j k l _ ir _ is' _ it
  exact (read ar as' at' (by rw [er, es, et]; exact D.project _ _ _ e)).imp_right
    (by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)

theorem fit {u m : Role → ℝ} {c w : ℝ} (hw : V.val D.grid ≤ w) (h : D.On V [0] c)
    (p : ∀ i, D.On V (ordinary i) (u i)) (q : ∀ i, D.On V (marks i ++ [10]) (m i)) :
    Fit V w (fun i => if i = 0 then c else S V (u i) (m i)) := by
  refine ⟨D.grid, D.supports, fun i a => D.shift V ?_ a, hw⟩
  dsimp only
  split
  next hi => subst i; exact h
  next hi => exact D.combine V hi (p i) (q i)

end Layout
/-- Count equal-weight letters before evaluating their common price. -/
theorem tally {α ι : Type} [DecidableEq ι] [Fintype ι] (l : List α)
    (f : α → ι) (w : ι → ℝ) :
    (l.map fun x => w (f x)).sum = ∑ i, ((l.map f).count i : ℝ) * w i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    simpa [ite_mul] using add_comm (w (f a)) (∑ i, ((l.map f).count i : ℝ) * w i)

def wide (i : Role) : Bool := i != 0 && i != 1 && i != 4

end Shannon.Axial.Slice
