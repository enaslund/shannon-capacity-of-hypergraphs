module

public import SevaLev.Codes

/-!
# Ordered progressions and the two linear maps

Encode a half-block by its sum and the differences from its last entry.
On any one sum fiber the possible steps of the other three coordinates
are precisely zero, the three unit vectors and (2,2,2).
-/

@[expose] public section
namespace Shannon.Lev

abbrev F := Fin 3
abbrev Pair := F × F
abbrev Triple := F × Pair
abbrev Residue := Triple × Triple

theorem diag : ∀ a, L3 a a a := by simp [L3]

theorem isCode_iff {ι : Type} {n : ℕ} (w : ι → Fin n → ZMod 3) :
    IsCode L3 w ↔ Function.Injective w ∧ LevFree (Set.range w) := by
  constructor
  · refine fun h => ⟨h.injective diag, ?_⟩
    rintro x d hd ⟨i, rfl⟩ ⟨j, hj⟩ ⟨k, hk⟩
    have e := h i j k (by
      intro a
      rw [hj, hk]
      change w i a + d a - w i a = w i a + d a + d a - (w i a + d a) ∧
        (w i a + d a - w i a = 0 ∨ w i a + d a - w i a = 1)
      simpa using hd a)
    exact add_left_cancel (a := w i) (by rw [add_zero, ← hj, e.1])
  · rintro ⟨inj, free⟩ i j k h
    have d : w j - w i = w k - w j := funext fun a => (h a).1
    have hz := free (w i) (w j - w i) (fun a => (h a).2) ⟨i, rfl⟩
      ⟨j, by simp⟩ ⟨k, by rw [add_sub_cancel, d, add_sub_cancel]⟩
    exact ⟨inj (sub_eq_zero.mp hz).symm, inj (sub_eq_zero.mp (d.symm.trans hz)).symm⟩

/-- The inverse of the coordinate change on four trits. -/
def half (s : F) (v : Triple) : Fin 4 → F :=
  let t := s + v.1 + v.2.1 + v.2.2
  ![t - v.1, t - v.2.1, t - v.2.2, t]

def total (x : Fin 4 → F) : F := x 0 + x 1 + x 2 + x 3

def proj (x : Fin 4 → F) : Triple := (x 3 - x 0, x 3 - x 1, x 3 - x 2)

theorem inverse (s : F) (v : Triple) : total (half s v) = s ∧ proj (half s v) = v := by
  obtain ⟨a, b, c⟩ := v
  revert s a b c
  decide +kernel

def step : Fin 5 → Triple := ![0, (1,0,0), (0,1,0), (0,0,1), (2,2,2)]

def moves (x y z : Triple) := ∃ i, y = x + step i ∧ z = y + step i

def R : Weak Residue := fun x y z => moves x.1 y.1 z.1 ∧ moves x.2 y.2 z.2

theorem R_diag (x : Residue) : R x x x :=
  ⟨⟨0, (add_zero _).symm, (add_zero _).symm⟩, ⟨0, (add_zero _).symm, (add_zero _).symm⟩⟩

private theorem binary_step (d : Fin 4 → F) (h : ∀ i, d i = 0 ∨ d i = 1)
    (hz : total d = 0) : ∃ i, proj d = step i := by
  have test : ∀ a b c e : F, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      (c = 0 ∨ c = 1) → (e = 0 ∨ e = 1) → a+b+c+e = 0 →
      ∃ i, (e - a, e - b, e - c) = step i := by decide +kernel
  exact test _ _ _ _ (h 0) (h 1) (h 2) (h 3) hz

private theorem total_sub (x y : Fin 4 → F) : total (x-y) = total x - total y := by
  simp only [total, Pi.sub_apply]
  abel

private theorem proj_sub (x y : Fin 4 → F) : proj (x-y) = proj x - proj y := by
  exact Prod.ext (sub_sub_sub_comm _ _ _ _)
    (Prod.ext (sub_sub_sub_comm _ _ _ _) (sub_sub_sub_comm _ _ _ _))

theorem half_read {s t u : F} {x y z : Triple}
    (h : ∀ i, L3 (half s x i) (half t y i) (half u z i)) :
    C3 s t u ∧ (s = t → moves x y z) := by
  have e : half t y - half s x = half u z - half t y := funext fun i => (h i).1
  have p := congrArg total e
  simp only [total_sub, (inverse _ _).1] at p
  refine ⟨(show ∀ a b c : F, b - a = c - b → C3 a b c by unfold C3; decide) s t u p, ?_⟩
  intro a
  obtain ⟨i, hi⟩ := binary_step (half t y - half s x) (fun j => (h j).2)
    (by rw [total_sub, (inverse _ _).1, (inverse _ _).1, a, sub_self])
  have hj := e ▸ hi
  simp only [proj_sub, (inverse _ _).2] at hi hj
  exact ⟨i, (sub_eq_iff_eq_add'.mp hi), (sub_eq_iff_eq_add'.mp hj)⟩

def block (s : Pair) (x : Residue) : Fin 8 → F :=
  Fin.append (half s.1 x.1) (half s.2 x.2)

def paired (H : Weak F) : Weak Pair :=
  fun x y z => H x.1 y.1 z.1 ∧ H x.2 y.2 z.2

theorem block_read {s t u : Pair} {x y z : Residue}
    (h : ∀ i, L3 (block s x i) (block t y i) (block u z i)) :
    paired C3 s t u ∧ (s = t → R x y z) := by
  have a := half_read (s := s.1) (t := t.1) (u := u.1) (x := x.1) (y := y.1) (z := z.1)
    (fun i => by simpa only [block, Fin.append_left] using h (i.castAdd 4))
  have b := half_read (s := s.2) (t := t.2) (u := u.2) (x := x.2) (y := y.2) (z := z.2)
    (fun i => by simpa only [block, Fin.append_right] using h (i.natAdd 4))
  exact ⟨⟨a.1, b.1⟩, fun e => ⟨a.2 (congrArg Prod.fst e), b.2 (congrArg Prod.snd e)⟩⟩

/-!
## Seven retained cells and two deleted ones

Types 0, 1 and 2 mark ordinary, special and deleted cells. The map B adds the
two projections from the four-trit halves. Its final two coordinates
are the cell. The finite checks use the 25 pairs of possible half-steps.
-/

def B (x : Residue) : Triple := x.1 + x.2
def cell (x : Residue) : Pair := (B x).2
def vertical (x : Residue) : Pair := (x.1.1, x.2.1)
def spare (x : Residue) : Pair := x.1.2

def kind (c : Pair) : F :=
  if c.1 + c.2 ≠ 2 then 0 else if c = (2,0) then 1 else 2

def g (c : Pair) : F := if c.1 = 2 then c.2 - 1 else c.1
def label (p : Triple) : F := p.1 + g p.2
def color (x : Residue) : F := label (B x)

def side (q : F) (b : Fin 2) : Fin 2 :=
  if q = 0 then 0 else if q = 1 then b else 1

def part (x : Residue × Fin 2) : Fin 2 := side (kind (cell x.1)) x.2

def ordinary : Fin 6 → Pair := ![(0,0), (0,1), (1,0), (1,2), (2,1), (2,2)]
def deleted : Fin 2 → Pair := ![(0,2), (1,1)]
def retained : Fin 7 → Pair := Fin.cons (2,0) ordinary

theorem ordinary_spec : Function.Injective ordinary ∧ ∀ i, kind (ordinary i) = 0 := by
  unfold Function.Injective; decide +kernel

theorem deleted_spec : Function.Injective deleted ∧ ∀ i, kind (deleted i) = 2 := by
  unfold Function.Injective; decide +kernel

theorem retained_spec : Function.Injective retained ∧ ∀ i, kind (retained i) ≠ 2 := by
  unfold Function.Injective; decide +kernel

/-- In a prescribed cell we can independently choose the color and
the three coordinates of the first projection. -/
def paint (c : Pair) (a : F) (v : Triple) : Residue :=
  (v, (a - g c, c) - v)

@[simp] theorem B_paint (c a v) : B (paint c a v) = (a - g c, c) := by
  simp [B, paint]

@[simp] theorem cell_paint (c a v) : cell (paint c a v) = c := by simp [cell]
@[simp] theorem color_paint (c a v) : color (paint c a v) = a := by
  simp [color, label]

/-- For the high part prescribe both vertical trits instead. -/
def fill (c t p : Pair) : Residue := ((t.1, p), (t.2, c - p))

@[simp] theorem cell_fill (c t p) : cell (fill c t p) = c := by simp [fill, cell, B]
@[simp] theorem vertical_fill (c t p) : vertical (fill c t p) = t := rfl
@[simp] theorem spare_fill (c t p) : spare (fill c t p) = p := rfl

variable {x y z : Residue}

theorem R.steps (h : R x y z) :
    ∃ i j, y = x + (step i, step j) ∧ z = y + (step i, step j) := by
  obtain ⟨⟨i, a, b⟩, j, c, d⟩ := h
  exact ⟨i, j, Prod.ext a c, Prod.ext b d⟩

theorem B_add (v w : Residue) : B (v + w) = B v + B w :=
  add_add_add_comm _ _ _ _

private def D (d : Triple) :=
  d ≠ 0 ∧ ((d.1 ≠ 2 ∧ d.2.1 ≠ 2 ∧ d.2.2 ≠ 2) ∨
            (d.1 ≠ 1 ∧ d.2.1 ≠ 1 ∧ d.2.2 ≠ 1))

/-- Every nonzero residual step has a nonzero, signed binary image. -/
private theorem directions : ∀ i j : Fin 5,
    (step i, step j) = (0 : Residue) ∨ D (step i + step j) := by
  unfold D; decide +kernel

private theorem rainbow (p d : Triple) (hd : D d)
    (a : kind p.2 ≠ 2) (b : kind (p+d).2 ≠ 2) (c : kind (p+d+d).2 ≠ 2) :
    C3 (label p) (label (p+d)) (label (p+d+d)) ∧ label p ≠ label (p+d) := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨u, v, w⟩ := d
  revert u v w x y z
  unfold D C3
  decide +kernel

theorem R.rainbow (h : R x y z) (a : kind (cell x) ≠ 2)
    (b : kind (cell y) ≠ 2) (c : kind (cell z) ≠ 2) :
    C3 (color x) (color y) (color z) ∧ (color x = color y → x = y ∧ y = z) := by
  obtain ⟨i, j, rfl, rfl⟩ := h.steps
  rcases directions i j with e|hd
  · rw [e, add_zero, add_zero]
    exact ⟨C3_diag _, fun _ => ⟨rfl, rfl⟩⟩
  simp only [cell, color, B_add, show B (step i, step j) = step i + step j from rfl] at *
  have q := Lev.rainbow _ _ hd a b c
  exact ⟨q.1, fun he => (q.2 he).elim⟩

/-- Fixed cells force stationary spare coordinates and binary vertical steps. -/
theorem R.vertical (h : R x y z) (e : cell x = cell y) :
    paired L3 (vertical x) (vertical y) (vertical z) ∧ spare x = spare y ∧ spare y = spare z := by
  obtain ⟨i, j, rfl, rfl⟩ := h.steps
  have k : (step i + step j).2 = 0 := by
    rw [cell, cell, B_add] at e
    exact add_left_cancel (a := (B x).2) (e.symm.trans (add_zero _).symm)
  have t : ∀ i j : Fin 5, (step i + step j).2 = 0 →
      (step i).2 = 0 ∧ (step i).1 ≠ 2 ∧ (step j).1 ≠ 2 := by decide +kernel
  have s : ∀ a d : F, d ≠ 2 → L3 a (a+d) (a+d+d) := by unfold L3; decide
  obtain ⟨u, v, w⟩ := t i j k
  exact ⟨⟨s _ _ v, s _ _ w⟩, by simp [spare, u]⟩

/-- A nonconstant walk on cells meets exactly one exceptional cell. -/
def types (u v w : F) : Prop :=
  (u = v ∧ v = w) ∨ (u = 0 ∧ v = 0) ∨ (v = 0 ∧ w = 0) ∨ (w = 0 ∧ u = 0)

private theorem cells (p : Pair) (i j : Fin 5) :
    let d := (step i + step j).2
    types (kind p) (kind (p+d)) (kind (p+d+d)) ∧
      (kind p = kind (p+d) → kind (p+d) = kind (p+d+d) → p = p+d ∧ p+d = p+d+d) := by
  obtain ⟨a,b⟩ := p
  revert i j a b
  unfold types
  decide +kernel

theorem R.cell_types (h : R x y z) :
    types (kind (cell x)) (kind (cell y)) (kind (cell z)) ∧
    (kind (cell x) = kind (cell y) → kind (cell y) = kind (cell z) →
      cell x = cell y ∧ cell y = cell z) := by
  obtain ⟨i, j, rfl, rfl⟩ := h.steps
  simp only [cell, B_add]
  exact cells (B x).2 i j

theorem R.parts {a b c : Fin 2} (h : R x y z) (d : S2 a b c) :
    S2 (part (x,a)) (part (y,b)) (part (z,c)) ∧
    (part (x,a) = 1 → part (y,b) = 1 → part (z,c) = 1 → cell x = cell y ∧ cell y = cell z) := by
  have test : ∀ u v w : F, types u v w → ∀ i j k, S2 i j k →
      S2 (side u i) (side v j) (side w k) ∧
      (side u i = 1 → side v j = 1 → side w k = 1 → u = v ∧ v = w) := by
    unfold types S2; decide +kernel
  obtain ⟨q, f⟩ := test _ _ _ h.cell_types.1 _ _ _ d
  exact ⟨q, fun i j k => h.cell_types.2 (f i j k).1 (f i j k).2⟩

end Shannon.Lev
