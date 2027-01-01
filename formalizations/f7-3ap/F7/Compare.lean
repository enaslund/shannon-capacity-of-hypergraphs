module

public import F7.Prefix

/-!
# Finite comparison at a common depth

After expansion, each digit string has a label, multiplier and final
vertex. The lookup table is checked at every expanded string. Two
strings determine the third in any progression, so the remaining
test is quadratic in the number of strings.
-/

@[expose] public section
namespace Shannon.Seven

def band (l : List Atom) : Set Word := {w | ∃ a ∈ l, w ∈ a.cell}

@[simp] lemma band_one (t : Atom) : band [t] = t.cell := by ext; simp [band]

lemma band_map (l : List Atom) (t : Atom) :
    band (l.map t.comp) = t.on (band l) := by
  ext x
  constructor
  · rintro ⟨b, hb, w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨_, ⟨a, ha, w, hw, rfl⟩, (t.put_comp a w).symm⟩
  · rintro ⟨_, ⟨a, ha, w, hw, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, w, hw, t.put_comp _ _⟩

lemma band_flatMap (l : List ℕ) (f : ℕ → List Atom) {w : Word} :
    w ∈ band (l.flatMap f) ↔ ∃ i ∈ l, w ∈ band (f i) := by
  constructor
  · rintro ⟨a, h, hw⟩
    obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp h
    exact ⟨i, hi, a, ha, hw⟩
  · rintro ⟨i, hi, a, ha, hw⟩
    exact ⟨a, List.mem_flatMap.mpr ⟨i, hi, ha⟩, hw⟩

namespace Compare

abbrev Entry := ℕ × Atom
abbrev Tag := ℕ × F × ℕ
abbrev Relation := ℕ → ℕ → ℕ → Bool

def index : Word → ℕ
  | [] => 0
  | d :: w => d.val + 7 * index w

def third : Word → Word → ℕ
  | a :: x, b :: y => (b + b - a).val + 7 * third x y
  | _, _ => 0

/-- Each 16-bit entry records the vertex in the low seven bits,
the multiplier in the next three and the label in the top six.
A zero word indicates a missing entry. -/
def read (table n : ℕ) : Option Tag :=
  let a := (table >>> (16 * n)) % 65536
  if a = 0 then none else some (a / 1024, ↑(a / 128 % 8), a % 128)

def check (R : Relation) (x y : Entry) : Option Tag → Bool
  | none => true
  | some (k,c,j) => R y.1 x.1 k ||
    (decide (x.2.c ≠ 0 ∧ x.2.c = -2*y.2.c ∧ x.2.c = c) && Q x.2.j y.2.j j)

def expand (d : ℕ) (l : List ℕ) (B : ℕ → List Atom) : List Entry :=
  l.flatMap fun i => (B i).flatMap fun a =>
    (a.extend (d - a.p.length)).map fun t => (i,t)

def valid (d table : ℕ) (l : List ℕ) (B : ℕ → List Atom) (R : Relation) : Bool :=
  let items := expand d l B
  items.all fun x =>
    decide (x.2.p.length = d ∧ read table (index x.2.p) = some (x.1,x.2.c,x.2.j)) &&
    items.all fun y => check R x y (read table (third x.2.p y.2.p))

lemma project {a b c u v w : Word} (h : ap (a ++ u) (b ++ v) (c ++ w))
    (e : a.length = b.length) (f : b.length = c.length) :
    third a b = index c ∧ ap u v w := by
  induction a generalizing b c with
  | nil =>
    have hb := List.length_eq_zero_iff.mp e.symm
    have hc := List.length_eq_zero_iff.mp (e.trans f).symm
    subst b c
    exact ⟨rfl, h⟩
  | cons i a ih =>
    cases b <;> cases c <;> simp only [List.length_cons, List.length_nil, Nat.succ.injEq] at *
    all_goals first | omega | skip
    obtain ⟨ei, ht⟩ := ap_cons.mp h
    obtain ⟨he, hh⟩ := ih ht e f
    exact ⟨by rw [third, index, he, ← show _ + _ = _ + _ from ei, add_sub_cancel_left], hh⟩

variable {d table : ℕ} {l : List ℕ} {B : ℕ → List Atom} {R : Relation}
    {i j k : ℕ} {x y z : Word}

lemma cover (hd : d ≤ 3) (hi : i ∈ l) (h : x ∈ band (B i)) :
    ∃ t, (i,t) ∈ expand d l B ∧ ∃ u, Path t.j u ∧ x = t.put u := by
  obtain ⟨a, ha, hx⟩ := h
  obtain ⟨t, ht, h⟩ := Atom.extension hx (d - a.p.length) (by omega)
  exact ⟨t, List.mem_flatMap.mpr ⟨i, hi, List.mem_flatMap.mpr ⟨a, ha,
    List.mem_map.mpr ⟨t, ht, rfl⟩⟩⟩, h⟩

theorem sound (hd : d ≤ 3) (h : valid d table l B R)
    (hi : i ∈ l) (hj : j ∈ l) (hk : k ∈ l)
    (hx : x ∈ band (B i)) (hy : y ∈ band (B j)) (hz : z ∈ band (B k))
    (e : ap x y z) : R j i k := by
  obtain ⟨a, ha, u, hu, rfl⟩ := cover hd hi hx
  obtain ⟨b, hb, v, hv, rfl⟩ := cover hd hj hy
  obtain ⟨c, hc, w, hw, rfl⟩ := cover hd hk hz
  simp only [valid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ea, _⟩, hh⟩ := h _ ha
  have eb := (h _ hb).1.1
  have ec := (h _ hc).1.1
  obtain ⟨proj, tail⟩ := project e (ea.trans eb.symm) (eb.trans ec.symm)
  have hit := hh _ hb
  rw [proj, (h _ hc).1.2] at hit
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
  rcases hit with hit | ⟨⟨hp, hsign, eq⟩, hq⟩
  · exact hit
  · change ap (dil a.c u) (dil b.c v) (dil c.c w) at tail
    change a.c = c.c at eq
    rw [← eq] at tail
    exact (Q.exclude hq hu hv hw (Signed.transfer hp hsign tail)).elim

def early (y x z : ℕ) := decide (x < y ∨ z < y ∨ (x = y ∧ y = z))

theorem agree {x y z : ℕ} (hx : y ≤ x) (hz : y ≤ z) (h : early y x z) :
    x = y ∧ y = z := by
  simp only [early, decide_eq_true_eq] at h
  omega

end Compare
end Shannon.Seven
