module

public import Shannon.Terminal
public import Shannon.Gates

@[expose] public section

/-!
# Checking a finite program of subset estimates

An instruction references earlier results by index. Its output records
the support it actually proves. A bad reference falls back to an initial
estimate, so correctness needs no assumptions on the input file.
-/
namespace Shannon.Ledger

open Tensor (Global Graph)
open Schedule

structure Seed where
  center : Expr
  left : Expr
  right : Expr
  alt : ℕ → ℕ → Bool → Bool → Bool → Array ℕ → Option Expr := fun _ _ _ _ _ _ => none

structure Slot where
  J : Finset ℕ
  mark : Option ℕ
  side : Bool
  price : Expr

def role (s : Bool) : Fin 3 := if s then 2 else 1

def Slot.Valid {α : Type} {T : Graph} (V : Global T) (φ : ℕ → ℝ)
    (B : Base α) (v : ℕ → ℝ) (s : Slot) : Prop :=
  ∃ r, B.Arm v V s.J s.mark (role s.side) r ∧ Est φ s.price r

def Seed.first (I : Seed) : Slot := ⟨∅,none,false,I.left⟩
def Seed.second (I : Seed) : Slot := ⟨∅,none,true,I.right⟩

def altSlot (k j : ℕ) (two mark side : Bool) (e : Expr) : Slot :=
  ⟨if two then {k,j} else {k}, if mark then some (if two then j else k) else none,side,e⟩

structure Ready {α : Type} {T : Graph} (V : Global T) (φ : ℕ → ℝ) (B : Base α)
    (i : α) (v : ℕ → ℝ) (I : Seed) : Prop where
  wt : ∀ j, 0 < B.w j
  center : B.role i = 0
  est : Est φ I.center (B.w i)
  first : I.first.Valid V φ B v
  second : I.second.Valid V φ B v
  alt : ∀ k j two mark side z e, (two = true → k ≠ j) → I.alt k j two mark side z = some e →
    (altSlot k j two mark side e).Valid V φ B v

variable {α : Type} {T : Graph} {V : Global T} {φ : ℕ → ℝ} {h x : ℝ → ℝ}
    {B : Base α} {i : α} {v : ℕ → ℝ} {I : Seed} {f : ℕ → Expr}

def extend (I : Seed) (f : ℕ → Expr) (a b : Slot) (k : ℕ)
    (active : Bool) (share p : ℕ) : Slot :=
  if a.J = b.J ∧ a.mark = none ∧ a.side = !b.side ∧ k ∉ b.J ∧
      (active = true → b.mark = none) ∧ b.mark ≠ some k then
    let m := if active then some k else b.mark
    let r := if active = b.side then
      mixture (min share (10^12)) (add (f k) I.center) b.price else b.price
    ⟨insert k b.J,m,b.side,gate p (add (f k) a.price) r⟩
  else I.first

lemma extend_valid (G : Good V h x φ) (R : Ready V φ B i v I)
    (F : ∀ j, Est φ (f j) (v j)) {a b : Slot}
    (A : a.Valid V φ B v) (K : b.Valid V φ B v) (k : ℕ) (active : Bool) (share p : ℕ) :
    (extend I f a b k active share p).Valid V φ B v := by
  unfold extend
  split
  case isFalse => exact R.first
  next h =>
    obtain ⟨eq,hm,hs,hk,ha,hn⟩ := h
    obtain ⟨c,C,ec⟩ := A
    obtain ⟨d,D,ed⟩ := K
    rw [eq,hm,hs] at C
    let m := if active then some k else b.mark
    have K' : B.Arm v V b.J m (role b.side) d := by
      unfold m
      split
      next he =>
        rw [ha he] at D
        exact Base.unmarked hk D
      exact D
    have h1 : Orders.advance (role (!b.side)) = role b.side := by
      cases b.side <;> rfl
    have h2 : role (!b.side) ≠ 0 := by cases b.side <;> decide
    rw [← h1] at K'
    have ek := F k
    by_cases he : active = b.side
    · have h3 : (if m = some k then (2:Fin 3) else 1) = Orders.advance (role (!b.side)) := by
        rw [h1, ← he]
        cases active <;> simp [m,role,hn]
      have Z := Base.center (B := B) (V := V) (v := v) i (R.wt i) R.center b.J none
      have step := Base.append_sum hk ek.1 h2 h3 Z C K'
      rw [h1] at step
      refine ⟨_,step,?_⟩
      simp only [he,ite_true]
      exact Est.gate G p (ek.mul ec) (Est.mix G.zero share (ek.mul R.est) ed)
    · have step := Base.append hk ek.1 h2 C K'
      rw [h1] at step
      refine ⟨_,step,?_⟩
      simp only [he,ite_false]
      exact Est.gate G p (ek.mul ec) ed

inductive Instruction
  | step (a b k : ℕ) (active : Bool) (share p : ℕ)
  | extra (k j : ℕ) (two mark side : Bool) (z : Array ℕ)

abbrev Stack := Array Slot

def initial (I : Seed) : Stack := #[I.first,I.second]

def fetch (I : Seed) (s : Stack) (a : ℕ) : Slot := s[a]?.getD I.first

def runOne (I : Seed) (f : ℕ → Expr) (s : Stack) : Instruction → Slot
  | .step a b k active share p =>
    extend I f (fetch I s a) (fetch I s b) k active share p
  | .extra k j two mark side z =>
    if two = true → k ≠ j then
      match I.alt k j two mark side z with
      | some e => altSlot k j two mark side e
      | none => I.first
    else I.first

def execute (I : Seed) (f : ℕ → Expr) (s : Stack) (code : List Instruction) : Stack :=
  code.foldl (fun t op => t.push (runOne I f t op)) s

def ValidStack (V : Global T) (φ : ℕ → ℝ) (B : Base α) (v : ℕ → ℝ) (s : Stack) : Prop :=
  ∀ r ∈ s, Slot.Valid V φ B v r

lemma fetch_valid (R : Ready V φ B i v I) {s : Stack} (H : ValidStack V φ B v s)
    (a : ℕ) : (fetch I s a).Valid V φ B v := by
  unfold fetch
  cases h : s[a]? with
  | none => exact R.first
  | some r => exact H _ (Array.mem_of_getElem? h)

lemma execute_valid (G : Good V h x φ) (R : Ready V φ B i v I)
    (F : ∀ j, Est φ (f j) (v j)) (code : List Instruction) :
    ValidStack V φ B v (execute I f (initial I) code) := by
  have H : ValidStack V φ B v (initial I) := by
    intro r hr
    simp [initial] at hr
    rcases hr with rfl | rfl
    · exact R.first
    · exact R.second
  suffices ∀ s, ValidStack V φ B v s → ValidStack V φ B v (execute I f s code) from this _ H
  induction code with
  | nil => exact fun _ h => h
  | cons op tail ih =>
    intro s hs
    apply ih (s.push (runOne I f s op))
    intro r hr
    rcases Array.mem_push.mp hr with hr | rfl
    · exact hs _ hr
    cases op with
    | step a b k active share p =>
      exact extend_valid G R F (fetch_valid R hs a) (fetch_valid R hs b) k active share p
    | extra k j two mark side z =>
      simp only [runOne]
      split
      next h =>
        split
        next e he => exact R.alt _ _ _ _ _ _ _ h he
        exact R.first
      exact R.first

end Shannon.Ledger
