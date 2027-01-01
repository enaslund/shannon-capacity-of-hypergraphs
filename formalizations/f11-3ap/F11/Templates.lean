module

public import F11.Sites

/-!
# The three projected orders

The first argument of a marker gives the digit preceding its site,
with 11 indicating an initial site. In the remaining list, 11 and 12
stand for the free alphabets B and D.
-/

@[expose] public section
namespace Shannon.F11.Sites

/-- A fixed leading digit followed by the given template. -/
def fixAt (x : ℕ) (t : List ℕ) : Entry := (.fix x, ⟨none,false,t⟩)

def mark (s : Source) (r : Bool) (d : ℕ) (t : List ℕ) : Entry :=
  (s,⟨if d == 11 then none else some d,r,t⟩)

def v0 := mark .v0 false
def v1 := mark .v1 false
def v4 := mark .v4 false
def r0 := mark .v0 true
def r1 := mark .v1 true
def r4 := mark .v4 true

def level0 : List Entry := [
  fixAt 0 [0], fixAt 5 [0], fixAt 0 [1], fixAt 6 [2], fixAt 0 [7],
  fixAt 5 [1], fixAt 0 [2], v0 11 [5], fixAt 6 [3], fixAt 6 [4],
  fixAt 5 [2], fixAt 5 [3], fixAt 5 [4]]

def level1 : List Entry := [
  fixAt 1 [1], fixAt 1 [3], fixAt 1 [4], fixAt 1 [7], fixAt 1 [0],
  v1 11 [5]]

def level4 : List Entry := [
  v4 11 [5], fixAt 4 [0], fixAt 4 [1], fixAt 4 [2], fixAt 4 [3],
  fixAt 4 [4]]

def ruleAABB : List Entry := [
  fixAt 6 [5,0,11], fixAt 6 [5,5,11], fixAt 6 [5,4,11], fixAt 5 [0,0,11], fixAt 0 [5,0,11],
  fixAt 6 [5,3,11], fixAt 0 [0,0,11], fixAt 1 [0,0,11], fixAt 6 [0,0,11], fixAt 5 [6,0,11],
  fixAt 0 [6,0,11], fixAt 6 [6,0,11], fixAt 6 [5,1,11], fixAt 6 [5,2,11], fixAt 5 [0,1,11],
  fixAt 0 [5,1,11], fixAt 0 [0,1,11], fixAt 5 [0,2,11], fixAt 0 [5,2,11], fixAt 0 [5,7,11],
  fixAt 6 [0,1,11], fixAt 6 [4,1,11], fixAt 5 [5,1,11], fixAt 0 [0,2,11], fixAt 0 [5,3,11],
  fixAt 1 [0,1,11], fixAt 6 [4,2,11], fixAt 5 [0,3,11], fixAt 6 [0,7,11], fixAt 6 [4,7,11],
  fixAt 6 [0,2,11], fixAt 0 [0,3,11], fixAt 6 [4,5,11], fixAt 5 [0,7,11], fixAt 5 [5,7,11],
  fixAt 0 [0,4,11], fixAt 0 [0,5,11], fixAt 0 [5,5,11], fixAt 1 [0,2,11], fixAt 6 [0,3,11],
  fixAt 6 [4,3,11], fixAt 6 [4,4,11], fixAt 1 [0,5,11], fixAt 6 [0,5,11], fixAt 5 [5,2,11],
  fixAt 1 [0,3,11], fixAt 1 [0,4,11], fixAt 6 [3,5,11], fixAt 1 [1,0,11], fixAt 1 [1,5,11],
  fixAt 6 [1,0,11], fixAt 1 [1,1,11], fixAt 0 [1,0,11], fixAt 5 [1,0,11], fixAt 1 [6,0,11],
  fixAt 6 [1,1,11], fixAt 1 [1,2,11], fixAt 0 [1,1,11], fixAt 6 [1,7,11], fixAt 6 [2,0,11],
  fixAt 6 [1,2,11], fixAt 6 [1,5,11], fixAt 5 [1,1,11], fixAt 4 [6,1,11], fixAt 0 [1,2,11],
  fixAt 6 [2,1,11], fixAt 1 [6,1,11], fixAt 1 [1,3,11], fixAt 6 [1,3,11], fixAt 5 [1,2,11],
  fixAt 0 [1,3,11], fixAt 5 [1,3,11], fixAt 0 [1,5,11], fixAt 5 [6,5,11], fixAt 4 [6,2,11],
  fixAt 5 [5,3,11], fixAt 0 [1,4,11], fixAt 5 [5,5,11], fixAt 6 [2,7,11], fixAt 1 [6,7,11],
  fixAt 1 [6,2,11], fixAt 1 [6,3,11], fixAt 1 [1,4,11], fixAt 5 [5,4,11], fixAt 6 [2,5,11],
  fixAt 1 [6,5,11], fixAt 5 [1,7,11], fixAt 2 [6,0,11], fixAt 6 [2,2,11], fixAt 6 [2,3,11],
  fixAt 2 [6,1,11], fixAt 5 [1,5,11], fixAt 0 [3,5,11], fixAt 3 [0,1,11], fixAt 0 [3,4,11],
  fixAt 5 [2,5,11], fixAt 2 [6,7,11], fixAt 2 [0,0,11], fixAt 5 [2,4,11], fixAt 6 [3,4,11],
  fixAt 2 [6,5,11], fixAt 4 [1,0,11], fixAt 5 [3,0,11], fixAt 2 [0,1,11], fixAt 2 [6,2,11],
  fixAt 5 [2,3,11], fixAt 0 [3,3,11], fixAt 5 [2,0,11], fixAt 0 [3,0,11], fixAt 3 [6,1,11],
  fixAt 6 [3,0,11], fixAt 4 [1,1,11], fixAt 2 [5,1,11], fixAt 4 [5,1,11], fixAt 5 [2,1,11],
  fixAt 0 [3,1,11], fixAt 1 [4,1,11], fixAt 5 [4,1,11], fixAt 2 [0,2,11], fixAt 3 [0,2,11],
  fixAt 4 [6,3,11], fixAt 3 [1,1,11], fixAt 5 [3,1,11], fixAt 4 [1,2,11], fixAt 2 [6,3,11],
  fixAt 1 [4,7,11], fixAt 5 [4,7,11], fixAt 5 [2,2,11], v0 11 [3,2,5], fixAt 2 [5,2,11],
  fixAt 2 [0,3,11], fixAt 2 [0,5,11], fixAt 1 [4,5,11], fixAt 5 [4,5,11], fixAt 2 [5,7,11],
  fixAt 4 [5,7,11], fixAt 1 [4,2,11], fixAt 3 [0,3,11], fixAt 2 [0,4,11], fixAt 1 [4,4,11],
  fixAt 5 [4,4,11], fixAt 4 [0,7,11], fixAt 1 [3,0,11], fixAt 3 [1,2,11], fixAt 4 [1,7,11],
  fixAt 4 [6,7,11], fixAt 3 [6,3,11], fixAt 2 [5,3,11], fixAt 3 [5,7,11], fixAt 3 [0,7,11],
  fixAt 3 [1,7,11], fixAt 3 [6,7,11], v0 4 [5,11], v1 4 [5,11], v0 3 [5,11],
  v1 3 [5,11], fixAt 2 [5,5,11], fixAt 4 [1,3,11], fixAt 4 [6,4,11], fixAt 3 [5,0,11],
  fixAt 4 [5,2,11], fixAt 3 [0,4,11], fixAt 5 [4,2,11], fixAt 3 [5,2,11], fixAt 4 [5,3,11],
  v4 4 [5,11], fixAt 3 [1,3,11], fixAt 2 [1,4,11], fixAt 3 [1,4,11], fixAt 2 [5,4,11],
  fixAt 4 [5,4,11], fixAt 4 [2,0,11], fixAt 1 [4,3,11], fixAt 5 [4,3,11], fixAt 3 [5,4,11],
  fixAt 4 [4,0,11], fixAt 4 [2,1,11], fixAt 1 [3,4,11], fixAt 4 [4,1,11], fixAt 4 [2,2,11],
  fixAt 4 [2,3,11], fixAt 4 [2,5,11], fixAt 4 [2,7,11], fixAt 3 [2,1,11], fixAt 4 [4,2,11],
  fixAt 3 [2,2,11], fixAt 3 [2,7,11], fixAt 3 [2,5,11], fixAt 1 [2,11,11], fixAt 2 [2,11,11],
  fixAt 2 [4,11,11], v4 3 [5,11], fixAt 3 [4,0,11], fixAt 4 [4,3,11], fixAt 3 [4,1,11],
  fixAt 3 [4,2,11], fixAt 3 [4,3,11], fixAt 3 [2,3,11], fixAt 3 [2,4,11], fixAt 3 [4,4,11],
  fixAt 2 [3,0,0], fixAt 6 [3,2,4], fixAt 0 [3,2,4], fixAt 6 [3,2,3], fixAt 5 [3,2,4],
  fixAt 1 [3,1,11], fixAt 4 [4,4,11], fixAt 1 [3,2,0], fixAt 6 [3,2,0], fixAt 0 [3,2,0],
  fixAt 1 [3,2,1], fixAt 5 [3,2,0], fixAt 6 [3,2,1], r0 11 [3,2,2], fixAt 5 [3,3,11],
  fixAt 5 [3,7,11], fixAt 5 [3,5,11], fixAt 1 [3,2,3], v1 11 [3,2,5], fixAt 1 [3,2,7],
  fixAt 2 [3,1,1], fixAt 2 [3,1,2], fixAt 2 [3,1,3], fixAt 5 [3,2,1], r1 11 [3,2,2],
  fixAt 5 [3,2,3], fixAt 1 [3,3,11], fixAt 4 [3,1,11], v4 11 [3,2,5], fixAt 4 [3,7,11],
  fixAt 4 [3,5,11], fixAt 4 [3,4,11], fixAt 2 [3,2,1], fixAt 2 [3,7,1], fixAt 2 [3,7,2],
  fixAt 4 [3,2,0], fixAt 4 [3,2,1], fixAt 4 [3,2,2], fixAt 4 [3,2,3], fixAt 4 [3,2,4],
  fixAt 4 [3,3,11], fixAt 2 [3,1,4], r4 11 [3,2,2], fixAt 2 [3,7,3], fixAt 3 [3,11,11],
  fixAt 2 [3,0,7], fixAt 2 [3,1,5], fixAt 2 [3,1,7], fixAt 2 [3,2,3], fixAt 2 [3,2,5],
  fixAt 2 [3,2,4], fixAt 2 [3,2,7], fixAt 2 [3,7,4], fixAt 2 [3,7,5], fixAt 2 [3,7,7],
  fixAt 2 [3,3,11], fixAt 2 [3,5,11], fixAt 2 [3,4,0], fixAt 2 [3,4,1], fixAt 2 [3,4,2],
  fixAt 2 [3,4,3], fixAt 2 [3,4,5]]

def ruleAB : List Entry := [
  v0 11 [5], fixAt 6 [4], fixAt 0 [4], fixAt 1 [0], fixAt 6 [3],
  fixAt 6 [0], fixAt 5 [4], fixAt 0 [0], fixAt 5 [0], fixAt 4 [0],
  fixAt 1 [1], fixAt 6 [1], fixAt 5 [1], v0 11 [2], v1 11 [2],
  fixAt 5 [3], v4 11 [5], fixAt 1 [3], v1 11 [5], fixAt 1 [7],
  fixAt 2 [1], fixAt 2 [2], fixAt 4 [1], v4 11 [2], fixAt 2 [7],
  fixAt 2 [5], fixAt 4 [4], fixAt 4 [3], fixAt 2 [4], fixAt 3 [11],
  fixAt 2 [3]]

def ruleABD : List Entry := [
  v0 11 [5,12], fixAt 6 [4,12], fixAt 0 [4,12], fixAt 1 [0,12], fixAt 6 [3,12],
  fixAt 6 [0,12], fixAt 5 [4,12], fixAt 0 [0,12], fixAt 5 [0,12], fixAt 4 [0,12],
  fixAt 1 [1,12], fixAt 6 [1,12], fixAt 5 [1,12], fixAt 6 [2,2], fixAt 5 [2,1],
  fixAt 0 [2,2], fixAt 0 [2,7], fixAt 6 [2,7], fixAt 0 [2,1], fixAt 5 [2,6],
  fixAt 1 [2,7], fixAt 0 [2,6], fixAt 1 [2,1], fixAt 6 [2,6], fixAt 6 [2,3],
  fixAt 1 [2,6], fixAt 6 [2,4], fixAt 1 [2,5], fixAt 5 [2,2], fixAt 6 [2,5],
  fixAt 0 [2,5], fixAt 5 [2,3], fixAt 5 [2,5], fixAt 1 [2,0], fixAt 1 [2,4],
  fixAt 5 [2,4], fixAt 5 [3,12], v4 11 [5,12], fixAt 1 [3,12], v1 11 [5,12],
  fixAt 1 [7,12], fixAt 2 [1,12], fixAt 4 [1,12], fixAt 2 [7,12], fixAt 2 [5,12],
  fixAt 2 [2,0], fixAt 4 [2,0], fixAt 4 [2,5], fixAt 2 [2,1], fixAt 2 [2,6],
  fixAt 4 [2,1], fixAt 4 [2,4], fixAt 2 [2,2], fixAt 2 [2,4], fixAt 4 [2,2],
  fixAt 4 [2,3], fixAt 2 [2,3], fixAt 4 [4,12], fixAt 4 [3,12], fixAt 2 [4,12],
  fixAt 3 [11,12], fixAt 2 [3,12]]

end Shannon.F11.Sites
