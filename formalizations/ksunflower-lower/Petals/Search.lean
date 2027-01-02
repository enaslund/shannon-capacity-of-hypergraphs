module

public import Petals.Column

/-!
# Exhaustive checking of five routes with repetition

The input and output states of the five routes are counted in base six.
An admissible input count must lead to an admissible output count. In
addition a common destination requires all five routes to be the same.
-/

@[expose] public section
namespace Shannon.Petals.Five
open Finset

abbrev State := Fin 3

def key (a : State) : ℕ := 6^a.val

def together (c : ℕ) : Bool := c == 5 || c == 30 || c == 180

structure Route (n : ℕ) where
  src : State
  dst : State
  tag : Fin n → Letter
  deriving DecidableEq

variable {n : ℕ}

namespace Search

/-- A summary of the rows chosen so far. -/
structure Counts (n : ℕ) where
  input : ℕ
  output : ℕ
  cols : Fin n → Column

def initial (n : ℕ) : Counts n := ⟨0,0,fun _ => ⟨0,0,0⟩⟩

def add (v : Counts n) (r : Route n) : Counts n :=
  ⟨key r.src + v.input, key r.dst + v.output, fun j => (v.cols j).add (r.tag j)⟩

def possible (d : ℕ) (v : Counts n) : Bool :=
  (List.ofFn v.cols).all (Column.fits d)

def same : List (Route n) → Bool
  | [] => true
  | r::rs => rs.all (fun t => decide (t = r))

/-- Test each possible first route, keeping it in the suffix so that
it can occur again. -/
def each {α : Type} (f : α → List α → Bool) : List α → Bool
  | [] => true
  | r::rs => f r (r::rs) && each f rs

def scan (A B : ℕ → Bool) : ℕ → Counts n → List (Route n) → List (Route n) → Bool
  | 0, v, seen, _ => !A v.input || (B v.output && (!together v.output || same seen))
  | d+1, v, seen, menu => each (fun r rest =>
      let u := add v r
      !possible (4-d) u || scan A B d u (r::seen) rest) menu

def check (A B : ℕ → Bool) (menu : List (Route n)) : Bool :=
  scan A B 5 (initial n) [] menu

end Search
end Shannon.Petals.Five
