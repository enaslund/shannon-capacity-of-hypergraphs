module

public import Shannon.Marked
public import Shannon.ParityRows
public import Shannon.Payments
public import Shannon.Certificate.Trees

/-!
# The certificate checker

Every row is a proved comparison of nonnegative Laurent expressions.
Its positive integer payments are checked individually. Subtotals only
cache results of reduction, with all fields compared in the kernel.
-/

@[expose] public section
namespace Shannon.Certificate
open Marker Laurent

def unpack (a : ℕ) : Samples := fun k =>
  let x := a >>> (54*k)
  (x % 2^27, (x >>> 27) % 2^27)

def indices (a : ℕ) : Indices := fun i => (a >>> (8*i)) % 256

def tree : ℕ → Plan
  | 1 => tree1
  | 2 => tree2
  | 3 => tree3
  | 4 => tree4
  | _ => tree5

lemma tree_ok (i : ℕ) : (tree i).ok := by
  unfold tree
  split
  · exact tree1_ok
  · exact tree2_ok
  · exact tree3_ok
  · exact tree4_ok
  · exact tree5_ok

inductive Row
  | contact (signed : Bool) (input f : ℕ)
  | edge (f : ℕ)
  | tags
  | parity (i j k : ℕ) (steps : List Step)
  | finite (tree input outer positions choices : ℕ)
  | slope (tree positions : ℕ)
  | fix (i : ℕ) (pos : Bool)

def expand (c : Samples) : Row → Poly
  | .contact s i j => dot (form c s j) (.single (d s i)) (.single (e s i))
  | .edge j => dot (form c true j) 0 1
  | .tags => .single (.rat 3 1 * .var 1 * .var 1 * .inv 4)
  | .parity i j k steps => parity c i j k steps
  | .finite k i j u f => finite c (tree k) (indices u) (fun _ => indices f) i j
  | .slope k u => derivative c (tree k) (indices u)
  | .fix i pos => .single (fixTerm c i pos)

variable (c : Samples) (V : Valuation)
local notation "X" => point c V

theorem expand_bound (ht : V.t ≤ target) (r : Row) : (expand c r).eval X ≤ 1 := by
  cases r with
  | contact s i j =>
    refine (dot_bound c V s j _ _).trans ?_
    rw [Poly.eval_single,Poly.eval_single]
    exact (contact c V s i).unit.le
  | edge j =>
    exact (dot_bound c V true j _ _).trans_eq (V.F_gauge.zero_left zero_le_one)
  | tags =>
    have h := V.tag_bound
    have hp := V.t_pos
    simp only [expand,Poly.eval_single,Term.eval,point,r,inv_inv, Nat.cast_ofNat,Nat.cast_one,div_one]
    field_simp
    linarith
  | parity i j k steps => exact parity_bound c V i j k steps
  | finite k i j u f => exact finite_bound c V _ (tree_ok k) _ _ _
  | slope k u => exact derivative_bound c V _ (tree_ok k)
  | fix i pos =>
    rw [expand,Poly.eval_single]
    exact fix_bound c V ht i pos

/-- The comparison, total multiplicity and packed payments. -/
abbrev Packet := Row × ℕ × ℕ

def batch (c : Samples) : List Packet → Bill
  | [] => .empty
  | (r,n,a)::ps => (Bill.row (expand c r) n a).add (batch c ps)

theorem batch_bound (ht : V.t ≤ target) (ps : List Packet) : (batch c ps).Bounds X 0 := by
  induction ps with
  | nil => exact Bill.empty_bounds
  | cons p ps ih =>
    exact (Bill.row_bounds (point_pos c V) (expand_bound c V ht p.1) p.2.1 p.2.2).combine ih

abbrev Totals := ℕ × ℕ × ℕ × ℕ × ℕ

def totals (p : Bill) : Totals :=
  (p.weight,p.score,p.columns.credit,p.columns.debit,p.columns.bound)

def readTotals (t : Totals) : Bill :=
  ⟨true,t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩

def agrees (p : Bill) (t : Totals) :=
  p.valid && p.weight == t.1 && p.score == t.2.1 &&
    p.columns.credit == t.2.2.1 && p.columns.debit == t.2.2.2.1 && p.columns.bound == t.2.2.2.2

lemma agrees_eq {p : Bill} {t : Totals} (h : agrees p t) : p = readTotals t := by
  rcases p with ⟨v,n,k,⟨a,b,d⟩⟩
  simp only [agrees, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

structure Checked (c : Samples) where
  result : Bill
  bound : ∀ V : Valuation, V.t ≤ target → result.Bounds (point c V) 0

def verify (ps : List Packet) (t : Totals) (h : agrees (batch c ps) t) : Checked c :=
  ⟨readTotals t,fun V ht => by rw [← agrees_eq h]; exact batch_bound c V ht ps⟩

def combine {c : Samples} : List (Checked c) → Bill
  | [] => .empty
  | p::ps => p.result.add (combine ps)

theorem conclude (ps : List (Checked c)) (h : (combine ps).wins) : target < capacity Cyclic3 := by
  obtain ⟨W,hW⟩ := Valuation.realize
  rw [← hW]
  by_contra! ht
  apply Bill.Bounds.impossible (x := point c W) _ h
  clear h
  induction ps with
  | nil => exact Bill.empty_bounds
  | cons p ps ih => exact (p.bound W ht).combine ih

end Shannon.Certificate
