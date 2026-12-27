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
  | part (s : Mask) (i : ℕ) (p : Linear)
  | split (s : Mask) (p q : Linear)

def Right (V : Global adm) (y : ℕ → ℝ) (w : World) : Entry → Prop
  | .form z => Supports V y z
  | .even z => Major V y z
  | .edge z => Edge V y z
  | .part s i p => Paid V y w s i p
  | .split s p q => PaidSplit V y w s p q

def axis : Tr Term := ⟨zero,one,zero⟩
def empty : Entry := .part ∅ 0 0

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

def mask : Entry → Mask
  | .part s .. | .split s .. => s
  | _ => ∅

def read (s : Mask) (j : ℕ) : Entry → Linear
  | .part t i a => if t = s ∧ i = j then a else 0
  | .split t a _ => if t = s ∧ j = 1 then a else 0
  | _ => 0

def pair (s : Mask) (e : Entry) : Linear × Linear :=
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

lemma Right.pair (h : Right V y w e) (s : Mask) :
    PaidSplit V y w s (e.pair s).1 (e.pair s).2 := by
  cases e <;> try exact (h.read s 1).start
  simp only [Entry.pair]
  split
  next he => subst s; exact h
  · exact Paid.zero.start

/-- A binary table keeps the cost of an individual reference logarithmic. -/
inductive Table where
  | nil
  | leaf (e : Entry)
  | fork (l r : Table)

namespace Table

def left : Table → Table
  | fork l _ => l
  | _ => nil

def right : Table → Table
  | fork _ r => r
  | _ => nil

def get : Table → ℕ → Entry
  | nil, _ => empty
  | leaf e, _ => e
  | fork l r, i => if i%2 = 0 then l.get (i/2) else r.get (i/2)

def set (t : Table) (i : ℕ) (e : Entry) : ℕ → Table
  | 0 => leaf e
  | n+1 => if i%2 = 0 then fork (t.left.set (i/2) e n) t.right
           else fork t.left (t.right.set (i/2) e n)

def Safe (V : Global adm) (y : ℕ → ℝ) (w : World) : Table → Prop
  | nil => True
  | leaf e => Right V y w e
  | fork l r => Safe V y w l ∧ Safe V y w r

variable {t : Table}

lemma Safe.get (h : Safe V y w t) (i : ℕ) : Right V y w (t.get i) := by
  induction t generalizing i with
  | nil => exact empty_ok
  | leaf => exact h
  | fork l r u v =>
    rw [Table.get]
    split
    · exact u h.1 _
    · exact v h.2 _

lemma Safe.set (h : Safe V y w t) (he : Right V y w e) (i n : ℕ) :
    Safe V y w (t.set i e n) := by
  induction n generalizing i t with
  | zero => exact he
  | succ n ih =>
    have k : Safe V y w t.left ∧ Safe V y w t.right := by
      cases t <;> first | exact h | exact ⟨trivial,trivial⟩
    rw [Table.set]
    split
    · exact ⟨ih k.1 _,k.2⟩
    · exact ⟨k.1,ih k.2 _⟩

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
