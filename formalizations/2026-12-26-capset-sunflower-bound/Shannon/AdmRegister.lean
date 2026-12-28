module

public import Shannon.AdmCarry
public import Shannon.AdmEvolution

@[expose] public section

/-!
# Reusing estimates in a signed product

Each stored row has one of five meanings. A class or split also
records the set of physical positions it uses. Reading with a wrong
type or inconsistent mask gives a valid trivial estimate.
-/

namespace Shannon.Adm.Partition
open Tensor

inductive Entry where
  | form (z : Tr Term)
  | even (z : Four Term)
  | edge (z : Tr Term)
  | part (s : Layout) (i : ℕ) (p : Linear)
  | split (s : Layout) (p q : Linear)

def Right (V : Global adm) (y : ℕ → ℝ) (w : World) : Entry → Prop
  | .form z => Supports V y z
  | .even z => Major V y z
  | .edge z => Edge V y z
  | .part s i p => Paid V y w s i p
  | .split s p q => PaidSplit V y w s p q

def axis : Tr Term := ⟨zero,one,zero⟩
def empty : Entry := .part (Layout.plain 0) 0 0

namespace Entry
def sign : Entry → Tr Term
  | .form z => z
  | _ => axis

def four : Entry → Four Term
  | .even z => z
  | _ => ⟨one,zero,zero,zero⟩

def slope : Entry → Tr Term
  | .edge z => z
  | _ => ⟨zero,zero,zero⟩

def mask : Entry → Layout
  | .part s .. | .split s .. => s
  | _ => (Layout.plain 0)

def read (s : Layout) (j : ℕ) : Entry → Linear
  | .part t i a => if t = s ∧ i = j then a else 0
  | .split t a _ => if t = s ∧ j = 1 then a else 0
  | _ => 0

def pair (s : Layout) (e : Entry) : Linear × Linear :=
  match e with
  | .split t a b => if s = t then (a,b) else (0,0)
  | other => (other.read s 1,0)

end Entry

variable {V : Global adm} {y : ℕ → ℝ} {w : World} {e : Entry}

lemma axis_ok : Supports V y axis :=
  ⟨⟨0,1,0⟩,⟨zero_ok,one_ok,zero_ok⟩,single⟩

lemma empty_ok : Right V y w empty := Paid.zero

lemma edge_zero : Edge V y ⟨zero,zero,zero⟩ := by
  refine ⟨⟨0,0,0⟩,⟨zero_ok,zero_ok,zero_ok⟩,?_⟩
  intro a b c d _ _ _ _
  simp only [zero_mul,add_zero]
  exact evenModel.lower V ![a,b,c,d] 0

lemma Right.sign (h : Right V y w e) : Supports V y e.sign := by
  cases e <;> first | exact h | exact axis_ok

lemma Right.four (h : Right V y w e) : Major V y e.four := by
  cases e <;> first | exact h | exact edge_zero.major

lemma Right.slope (h : Right V y w e) : Edge V y e.slope := by
  cases e <;> first | exact h | exact edge_zero

lemma Right.read (h : Right V y w e) (s j) : Paid V y w s j (e.read s j) := by
  cases e <;> try exact Paid.zero
  · simp only [Entry.read]
    split
    next he => obtain ⟨rfl,rfl⟩ := he; exact h
    · exact Paid.zero
  · simp only [Entry.read]
    split
    next he => obtain ⟨rfl,rfl⟩ := he; exact PaidSplit.forget h
    · exact Paid.zero

lemma Right.pair (h : Right V y w e) (s : Layout) :
    PaidSplit V y w s (e.pair s).1 (e.pair s).2 := by
  cases e <;> try exact (h.read s 1).start
  simp only [Entry.pair]
  split
  next he => subst s; exact h
  · exact Paid.zero.start

/-- A binary table keeps the cost of an individual reference logarithmic. -/
structure Table where
  entries : Reverse.Trie Entry

namespace Table
open Reverse

def nil : Table := ⟨.nil⟩

def get (t : Table) (i : ℕ) : Entry := t.entries.read empty (i%1024) 10

def set (t : Table) (i : ℕ) (e : Entry) : Table :=
  ⟨t.entries.modify empty i (fun _ => e) 10⟩

def Safe (V : Global adm) (y : ℕ → ℝ) (w : World) (t : Table) :=
  ∀ i, i < 2^10 → Right V y w (t.entries.read empty i 10)

/-- Each stored reference depends on the temporary values at its own row. -/
def Stable (V : Global adm) (y : ℕ → ℝ) (w : World) (t : Table) :=
  ∀ i, i < 2^10 → ∀ z, AgreesAt i y z → Right V z w (t.entries.read empty i 10)

variable {t : Table}

lemma stable_nil : Stable V y w .nil := by
  intro i _ z _
  rw [nil,Trie.read_nil]
  exact empty_ok

lemma Stable.safe (h : Stable V y w t) : Safe V y w t :=
  fun i hi => h i hi y (fun _ _ => rfl)

lemma Safe.get (h : Safe V y w t) (i : ℕ) : Right V y w (t.get i) :=
  h _ (Nat.mod_lt i (by decide : 0 < 1024))

lemma Stable.set {i : ℕ} {z : ℕ → ℝ} (h : Stable V y w t) (hi : i < 2^10)
    (same : ∀ j, j ≠ i → AgreesAt j z y)
    (fresh : ∀ u, AgreesAt i z u → Right V u w e) :
    Stable V z w (t.set i e) := by
  intro j hj u he
  simp only [Table.set]
  by_cases k : i = j
  · subst j
    rw [Trie.read_modify]
    exact fresh u he
  · rw [Trie.read_other empty t.entries (fun _ => e) hi hj k]
    exact h j hj u fun l hl => (he l hl).trans (same j (Ne.symm k) l hl).symm

def sign (t : Table) (j : ℕ) := choose (t.get (j/2)).sign j
def four (t : Table) (j : ℕ) :=
  let z := (t.get (j/2)).four
  if j%2 = 1 then z.flip else z

def bank (t : Table) (f : ℕ → ℕ) : Bank Term := ⟨t.sign ∘ f,t.four ∘ f⟩

lemma Safe.sign (h : Safe V y w t) (j) : Supports V y (t.sign j) :=
  (h.get _).sign.choose _

lemma Safe.four (h : Safe V y w t) (j) : Major V y (t.four j) := by
  simp only [Table.four]
  split
  · exact (h.get _).four.flip
  · exact (h.get _).four

lemma Safe.bank (h : Safe V y w t) (f : ℕ → ℕ) : Good V y (t.bank f) :=
  ⟨fun _ => h.sign _,fun _ => h.four _⟩

end Table
end Shannon.Adm.Partition
