module

public import Shannon.GlobalRows
public import Shannon.Comparisons
public import Shannon.RankRow
public import Shannon.LedgerCheck

@[expose] public section

/-!
# Reading a product witness
The parser is a total function. The proofs of the row inequalities do
not assume that the parser, the input translator or a search was correct.
-/

namespace Shannon.Ledger

def fields (s : String) : List ℕ :=
  (s.splitOn " ").map fun t => t.toNat?.getD 0

def readInstruction (s : String) : Instruction :=
  match fields s with
  | [a,b,k,active,share,p] => .step a b k (active == 1) share p
  | k::j::two::mark::side::z => .extra k j (two == 1) (mark == 1) (side == 1) z.toArray
  | _ => .step 0 0 0 false 0 0

def readLast (s : String) (ops : List String) : Program :=
  let code := ops.map readInstruction
  match fields s with
  | [m,p,n,l,r,b,c,sr,pr,se,pe] => ⟨code,.paired n l r b c sr pr se pe,m,p⟩
  | [m,p,n,l,r] => ⟨code,.plain n l r,m,p⟩
  | _ => ⟨[],.plain 0 0 1,0,0⟩

structure ProductInput where
  seed : Array ℕ
  ids : Array ℕ
  prog : Program

def ProductInput.atPos (b : ProductInput) (j : ℕ) := b.ids[j+1]?.getD 0
def ProductInput.term (b : ProductInput) := b.ids[0]?.getD 0
def ProductInput.source (b : ProductInput) (j : ℕ) := b.seed[j]?.getD 0
def ProductInput.tape (b : ProductInput) := b.seed.extract 8 b.seed.size

def readProduct (s : String) : ProductInput :=
  let empty : ProductInput := ⟨#[],#[],⟨[],.plain 0 0 1,0,0⟩⟩
  if s = "" then empty else
  match s.splitOn "|" with
  | start :: factors :: finish :: ops =>
    ⟨(fields start).toArray, (fields factors).toArray, readLast finish ops⟩
  | _ => empty

def sunProduct (b : ProductInput) : Expr :=
  let f := fun j => sunFactor (b.atPos j)
  let t := sunFactor b.term
  if b.source 0 = 0 then
    bRow f t (sunFactor (b.source 1)) (b.source 2) (b.source 3) b.prog
  else nRow f t (fun j => sunFactor (b.source (j+1))) b.tape b.prog

def localProduct (b : ProductInput) : Local := localRun b.atPos b.term b.prog

structure Line where
  data : Array ℕ
  left : String
  right : String

/-- A row consists of integer fields and two optional program strings. -/
abbrev Row := List ℕ × String × String

def line (r : Row) : Line := ⟨r.1.toArray, r.2.1, r.2.2⟩

def parseRow (s : String) : Row :=
  match s.splitOn "@" with
  | a :: rest => ⟨fields a,rest[0]?.getD "",rest[1]?.getD ""⟩
  | _ => ⟨[],"",""⟩

def parseRows (s : String) := (s.trimAscii.toString.splitOn "\n").map parseRow

def Line.arg (l : Line) (i : ℕ) := l.data[i]?.getD 0

def sunEntry (l : Line) : Expr :=
  if l.arg 1 = 3 then sunProduct (readProduct l.left)
  else sunCmp (l.arg 1) (l.arg 2)

def weighted (entry : Line → Expr) (s : Row) : Expr :=
  let l := line s
  scale (frac (l.arg 0)) (entry l)

/-- Each row can be evaluated independently. Collect results in input order. -/
def rows (entry : Line → Expr) (s : List Row) : List Expr :=
  let tasks := s.map fun l => Task.spawn fun _ => weighted entry l
  tasks.map Task.get

theorem rows_eq (entry : Line → Expr) (s : List Row) :
    rows entry s = s.map (weighted entry) := by
  simp only [rows, List.map_map]
  rfl

end Shannon.Ledger
