module

public import Shannon.WeaveRun
public import Shannon.CapPrice
public import Shannon.CapTree

@[expose] public section

/-!
# Starting and paying for a signed projection

The initial alphabet can be supplied by seven binary factors, the
seven-coordinate capset construction, or a local signed price.
Mixtures in each seven-factor row are taken in the order of the tape.
-/
namespace Shannon.Weave
open Ledger Schedule Target Target.Nested CapPrice
open Tensor (Global)

variable {V : Global cap} {h x : ℝ → ℝ} {φ : ℕ → ℝ}

def foldRow (f : ℕ → Expr) (s : ℕ → ℕ) (off : ℕ) : List ℕ → Expr
  | [] => []
  | [m] => monomial f m 7
  | m::n::ms => mixture (min (s (off+ms.length)) (10^12))
      (foldRow f s off (n::ms)) (monomial f m 7)

private lemma foldRow_ok {v : ℕ → ℝ} {f : ℕ → Expr} (G : Good V h x φ)
    (F : ∀ i, Est φ (f i) (v i)) (s : ℕ → ℕ) (off : ℕ) (ms : List ℕ) (hn : ms ≠ []) :
    Est φ (foldRow f s off ms) (rowMass v ms) := by
  induction ms with
  | nil => contradiction
  | cons m ms ih =>
    cases ms with
    | nil => simpa [foldRow,rowMass,weight] using monomial_est F m 7
    | cons n ms =>
      rw [foldRow,show rowMass v (m::n::ms) = rowMass v (n::ms) + weight v m by
        simp [rowMass,add_comm]]
      exact Est.mix G.zero _ (ih (by simp)) (monomial_est F m 7)

def sevenSeed (f : ℕ → Expr) (s : ℕ → ℕ) : Seed :=
  let r := fun j o => foldRow f s o (sevenRows j).reverse
  { center := gate (s 40) (r 0 0) (r 7 0)
    left := gate (s 43) (r 1 6)
      (mixture (min (s 42) (10^12)) (r 8 32) (gate (s 41) (r 2 0) (r 3 10)))
    right := gate (s 46) (r 4 19)
      (mixture (min (s 45) (10^12)) (r 9 36) (gate (s 44) (r 5 0) (r 6 23))) }

def initialFactor (l : Ledger.Line) (j : ℕ) := localFactor (l.arg (j+2))

def binaryBill (p : Plan) (l : Ledger.Line) :=
  bill p (sevenSeed (fun j => (initialFactor l j).ratio) (fun j => l.arg (j+9))) (cost (initialFactor l) 7)

private theorem binary_ok (G : Good V h x φ) (p : Plan) (l : Ledger.Line) :
    value φ (binaryBill p l) ≤ 0 := by
  choose w hw using fun (j : ℕ) => localFactor_ok G (l.arg (j+2))
  have F (j) : Priced V φ (initialFactor l j) (w j) := hw j
  let s := fun j => l.arg (j+9)
  have row (i : Fin 10) (o : ℕ) : Est φ
      (foldRow (fun j => (initialFactor l j).ratio) s o (sevenRows i).reverse) (rowMass w (sevenRows i)) := by
    have hn : ∀ j, (sevenRows j).reverse ≠ [] := by decide
    simpa only [rowMass,List.map_reverse,List.sum_reverse] using
      foldRow_ok G (f := fun j => (initialFactor l j).ratio) (fun j => (F j).1) s o _ (hn i)
  refine bill_ok (i := (0 : Fin 3)) (B := basic (sevenA V w) (sevenB V w) (sevenC V w))
    G p ?_ (seedSeven V w (fun j => (F j).1.1)).2.2.2 (cost_le F 7)
  intro v
  exact readyBasic V v (Est.gate G (s 40) (row 0 0) (row 7 0))
    (Est.gate G (s 43) (row 1 6) (Est.mix G.zero (s 42) (row 8 32)
      (Est.gate G (s 41) (row 2 0) (row 3 10))))
    (Est.gate G (s 46) (row 4 19) (Est.mix G.zero (s 45) (row 9 36)
      (Est.gate G (s 44) (row 5 0) (row 6 23))))

def sevenBill (p : Plan) := bill p CapTree.source (scale 7 (unit 1))

private theorem seven_ok (G : Good V h x φ) (p : Plan)
    (ht : φ 1 = rightBound (capacity C3)) (hl : φ 5 = rightBound (zP V))
    (hr : φ 6 = rightBound (zM V)) : value φ (sevenBill p) ≤ 0 := by
  have h₀ : Est φ (constQ (lg 12 1)) 12 := by
    simpa only [Nat.cast_ofNat] using Est.num G.zero 12 (by decide)
  have h₁ : 0 < zP V := by linarith [(zP_bounds V).1]
  have h₂ : 0 < zM V := by linarith [(zM_bounds V).1]
  refine bill_ok (B := basic 12 (zP V) (zM V)) (i := 0) G p
    (fun v => readyBasic V v h₀ (slot h₁ hl) (slot h₂ hr)) (seven V) ?_
  rw [value_scale,value_unit,ht,Rat.cast_ofNat,rightBound,Real.log_pow,Nat.cast_ofNat,
    mul_div_assoc]
  exact le_rfl

def localBill (a b : ℕ) (p : Plan) :=
  let e := add (constQ (lg a b)) (unit 2)
  bill p {center := constQ (lg 12 1),left := e,right := e} (unit 3)

theorem local_ok (G : Good V h x φ) {u z : ℝ} (hu : 0 < u)
    (i : φ 2 = rightBound u) (j : φ 3 = rightBound z) (a b : ℕ) (p : Plan)
    (d : 0 < a ∧ 0 < b)
    (e : A V 12 ((a:ℝ)/b * u) ((a:ℝ)/b * u) = z) : value φ (localBill a b p) ≤ 0 := by
  have h₀ : Est φ (constQ (lg 12 1)) 12 := by
    simpa only [Nat.cast_ofNat] using Est.num G.zero 12 (by decide)
  have arm := (rat G.zero d.1 d.2).mul (slot hu i)
  exact bill_ok G p (fun v => readyBasic V v h₀ arm arm) e.le
    (by rw [value_unit,j])

def crown (l : Ledger.Line) : CapLedger.Line :=
  let p := read l
  match l.arg 1 with
  | 0 => ⟨0,0,0,2,4,sevenBill p⟩
  | 1 => ⟨0,0,0,0,0,binaryBill p l⟩
  | 12 => ⟨12,13,0,0,0,localBill 9 2 p⟩
  | j =>
    let i := 14 + 2 * ((j-13) % 11)
    ⟨i,i+1,0,0,0,localBill 1 1 p⟩

theorem fixed_ok (G : Good V h x φ) (l : Ledger.Line) (ht : φ 1 = rightBound (capacity C3))
    (hl : φ 5 = rightBound (zP V)) (hr : φ 6 = rightBound (zM V)) :
    value φ (sevenBill (read l)) ≤ 0 := seven_ok G _ ht hl hr

theorem prefix_ok (G : Good V h x φ) (l : Ledger.Line) :
    value φ (binaryBill (read l) l) ≤ 0 := binary_ok G _ _

end Shannon.Weave
