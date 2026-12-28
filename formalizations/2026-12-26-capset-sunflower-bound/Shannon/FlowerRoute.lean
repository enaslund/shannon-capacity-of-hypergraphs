module

public import Shannon.FlowerSources

@[expose] public section

/-!
# Binary positions on a signed input

A route starts with a signed alphabet or a shell. An instruction prices
one of the two arms on a subset of the positions. To add a position,
its doubled side uses the opposite ordinary arm on the smaller subset.
Its singleton side uses the same arm, retaining any earlier mark. The
center goes to arm 1 unless this very position is marked.

The two low bits select a starting arm, a shell split, or an extension.
Then come a two-bit mark, a six-bit position, a twelve-bit gate, the arm
bit, and two fourteen-bit references counted backwards from the last row.
-/

namespace Shannon.Flower.Wide
open Tensor Target Schedule

structure Route where
  depth : ℕ
  paired : Bool
  tags : ℕ
  last : ℕ
  tape : List ℕ
  output : ℕ
  gates : ℕ

namespace Route

structure Seed where
  center : Quote
  first : Quote
  second : Quote
  extra : Option Quote

structure Entry where
  mask : ℕ
  mark : Option ℕ
  side : Bool
  price : Quote

/-- Keep blocks of 32 results so that the cost of a long backward
reference is bounded by the number of blocks plus 32. -/
structure Stack where
  fresh : List Entry
  n : ℕ
  blocks : List (List Entry)

def empty : Stack := ⟨[],0,[]⟩

def Stack.push (a : Stack) (p : Entry) : Stack :=
  if a.n = 31 then ⟨[],0,(p::a.fresh)::a.blocks⟩
  else ⟨p::a.fresh,a.n+1,a.blocks⟩

def Stack.read (a : Stack) (i : ℕ) (z : Entry) :=
  if i < a.n then a.fresh[i]?.getD z
  else ((a.blocks[(i-a.n)/32]?.getD [])[(i-a.n)%32]?).getD z

def Seed.initial (u : Seed) (s : Bool) : Entry :=
  ⟨0,none,s,if s then u.second else u.first⟩

def arm (s : Bool) : Fin 3 := if s then 2 else 1

variable (f : Route) (b : Book) (u : Seed)

def token (j : ℕ) := word 12 f.tags j
def factor (j : ℕ) := b.ratio (f.token j)
def gate (j : ℕ) := word 12 f.gates j

def mark (k : ℕ) := if k = 0 then none else some (f.depth+(k-1))

def splitShell (j : ℕ) (m : Option ℕ) (i : ℕ) : Entry :=
  if j < f.depth+2 ∧ (m = none ∨ m = some j) then
    match u.extra with
    | some e =>
      let t := f.factor b j
      let y := if m = none then u.second+t*u.center else u.second
      ⟨2^j,m,false,b.sun i (e+t*u.second) y⟩
    | none => u.initial false
  else u.initial false

def Fits (p q : Entry) (j : ℕ) (m : Option ℕ) (s : Bool) : Prop :=
  j < f.depth+2 ∧ p.mask.testBit j = false ∧ p.mark = none ∧ p.side = (!s) ∧
  q.mask = p.mask ∧ q.mark = (if m = some j then none else m) ∧ q.side = s

instance (p q j m s) : Decidable (f.Fits p q j m s) := by unfold Fits; infer_instance

def extend (p q : Entry) (j : ℕ) (m : Option ℕ) (s : Bool) (i : ℕ) : Entry :=
  if f.Fits p q j m s then
    let t := f.factor b j
    let y := if (if m = some j then (2:Fin 3) else 1) = arm s
      then q.price+t*u.center else q.price
    ⟨p.mask ||| 2^j,m,s,b.sun i (t*p.price) y⟩
  else u.initial false

def eval (a : Stack) (k : ℕ) : Entry :=
  let j := k / 16 % 64
  let m := f.mark (k/4%4)
  let i := k / 1024 % 4096
  match k%4 with
  | 0 => u.initial false
  | 1 => u.initial true
  | 2 => f.splitShell b u j m i
  | _ =>
    let p := a.read ((k >>> 23) % 16384) (u.initial false)
    let q := a.read (k >>> 37) (u.initial false)
    f.extend b u p q j m (k.testBit 22) i

def run := f.tape.foldl (fun a k => a.push (f.eval b u a k)) empty

def bits (m : ℕ) := (Finset.range (f.depth+2)).filter (fun i => m.testBit i = true)

lemma bits_empty : f.bits 0 = ∅ := by simp [bits]

lemma bits_insert {j : ℕ} (hj : j < f.depth+2) (m : ℕ) :
    f.bits (m ||| 2^j) = insert j (f.bits m) := by
  ext i
  by_cases h : j = i
  · subst i
    simp [bits,Nat.testBit_two_pow,hj]
  · simp [bits,Nat.testBit_two_pow,h,Ne.symm h]

lemma bits_single {j : ℕ} (hj : j < f.depth+2) : f.bits (2^j) = {j} := by
  simpa [bits_empty] using f.bits_insert hj 0

lemma bits_low : f.bits (2^f.depth-1) = Finset.range f.depth := by
  ext i
  simp [bits,Nat.testBit_two_pow_sub_one]
  omega

end Route
end Shannon.Flower.Wide
