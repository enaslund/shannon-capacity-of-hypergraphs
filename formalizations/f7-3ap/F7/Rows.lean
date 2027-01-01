module

public import F7.Lookup
public import F7.RowData

/-!
# The twelve rows and the three deferred choices

A column of base b holds one digit and its entire continuation. Label
4 may use a free continuation. A tail consists of the last 23 terms
of row 6, including the two exchanged terms. At a line term the first
digit is an affine function of one deferred parameter.
-/

@[expose] public section
namespace Shannon.Seven

def columnAtom (b a : ℕ) : Atom :=
  ⟨[↑a - 1], if a = 4 then 3 else 1, if a = 4 then 8 else b + a⟩

def columns (b : ℕ) := (List.range 5).map (columnAtom b)

def vary (t : Atom) (s r : F) : Atom :=
  {t with p := (t.p.headD 0 + s*r) :: t.p.tail}

def tailAtoms (i : ℕ) : List Atom :=
  let (t, s) := tailInfo i
  if s = 0 then [t] else (List.range 5).map (fun r => vary t s r)

def tails := tailIds.flatMap tailAtoms

/-- Turn a pending successor into the possible actual graph prefixes. -/
def pieces (i : ℕ) : List Atom :=
  if i = 12 then columns 0
  else if i = 13 then columns 4
  else if i = 14 then tails
  else [⟨[],1,i⟩]

def pool (i : ℕ) := band (pieces i)

lemma empty_put (i : ℕ) : Atom.put ⟨[],1,i⟩ = id := by funext w; simp [Atom.put, dil_one]

lemma pool_eq {i : ℕ} (hi : i < 12) : pool i = state i := by
  simp only [pool, pieces, ite_eq_right (show i ≠ 12 by omega), ite_eq_right (show i ≠ 13 by omega),
    ite_eq_right (show i ≠ 14 by omega), band_one]
  simp [Atom.cell, Atom.on, empty_put]

lemma pool_pos (M : Market) {i : ℕ} (hi : i < 15) : 0 < M.price (pool i) := by
  have ht : (List.range 15).all fun r =>
      (pieces r).any fun a => decide (a.j < 70) := by decide +kernel
  obtain ⟨a, ha, ha'⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht i (List.mem_range.mpr hi))
  obtain ⟨w, hw⟩ := state_nonempty (of_decide_eq_true ha')
  exact M.pos ⟨_, a, ha, w, hw, rfl⟩

def rowAtoms (i k : ℕ) := (pieces (row i k).j).map (row i k).comp
def rowCell (i k : ℕ) := band (rowAtoms i k)

/-- Reserve one state-6 copy, marking the successor of 32 as free. -/
def frontAtom (k : ℕ) := if k = 0 then {row 6 k with j := 8} else row 6 k
def frontAtoms (k : ℕ) := (pieces (frontAtom k).j).map (frontAtom k).comp

def frontRel (y x z : ℕ) := (frontPairs[y]?.getD []).contains (x,z)
def tailRel (y x z : ℕ) := (tailPairs[y]?.getD []).contains (x,z)

def accepts (i : ℕ) (l : List Atom) := l.all fun t => follows t.j t.c i 1 t.p

lemma accepts.inside {i : ℕ} {l : List Atom} (h : accepts i l) : band l ⊆ state i := by
  rintro _ ⟨a, ha, hx⟩
  exact Atom.inside (List.all_eq_true.mp h a ha) hx

set_option maxHeartbeats 2000000 in
theorem row_properties :
    ∀ i ∈ List.range 12, ∀ k ∈ labels i,
      (row i k).c ≠ 0 ∧ (row i k).j < 15 ∧ accepts i (rowAtoms i k) := by
  have h : (List.range 12).all fun i => (labels i).all fun k =>
      decide ((row i k).c ≠ 0 ∧ (row i k).j < 15) && accepts i (rowAtoms i k) := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem row_inside {i k : ℕ} (hi : i < 12) (hk : k ∈ labels i) : rowCell i k ⊆ state i :=
  accepts.inside (row_properties i (List.mem_range.mpr hi) k hk).2.2

theorem row_price (M : Market) {i k : ℕ} (hi : i < 12) (hk : k ∈ labels i) :
    M.price (pool (row i k).j) * δ ^ (row i k).p.length ≤ M.price (rowCell i k) := by
  rw [rowCell, rowAtoms, band_map]
  exact Atom.lower M (row_properties i (List.mem_range.mpr hi) k hk).1 _

theorem front_inside {i : ℕ} (hi : i ∈ labels 6) : band (frontAtoms i) ⊆ state 6 := by
  have h : (labels 6).all fun k => accepts 6 (frontAtoms k) := by decide +kernel
  exact accepts.inside (List.all_eq_true.mp h i hi)

theorem front_seven : band (frontAtoms 7) = pool 14 := by
  rw [frontAtoms, band_map]
  change Atom.on ⟨[],1,14⟩ (pool 14) = pool 14
  simp [Atom.on, empty_put]

theorem front_short {i : ℕ} (hi : i < 7) : band (frontAtoms i) = (frontAtom i).cell := by
  have h : (List.range 7).all (fun i => decide ((frontAtom i).j < 12)) := by decide +kernel
  rw [frontAtoms, band_map]
  exact congrArg (frontAtom i).on (pool_eq (of_decide_eq_true
    (List.all_eq_true.mp h i (List.mem_range.mpr hi))))

theorem free_cell {k : ℕ} (hk : k ∈ labels 8) : rowCell 8 k = (row 8 k).cell := by
  have h : (labels 8).all (fun i => decide ((row 8 i).j < 12)) := by decide +kernel
  rw [rowCell, rowAtoms, band_map]
  exact congrArg (row 8 k).on (pool_eq (of_decide_eq_true (List.all_eq_true.mp h k hk)))

end Shannon.Seven
