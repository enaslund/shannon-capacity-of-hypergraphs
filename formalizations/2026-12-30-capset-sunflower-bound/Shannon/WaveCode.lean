module

public import Shannon.WaveLast
public import Shannon.History
public import Shannon.ParityTable

@[expose] public section

/-!
# Checking the two signed estimates on each mask

A half-instruction names a prior pair by its distance, the next site
and a supporting line. The two halves can choose different final sites
but have to produce the same mask. A failed match leaves only the
initial signed letter available.
-/

namespace Shannon.Axial.Wave.Masks
open Tensor Target Tangent
open Shannon.Axial.Masks (Table sites board)

structure Pair where
  mask : ℕ
  x : Price
  y : Price

/-- Three ordered contacts and the supporting lines in evaluation order. -/
structure Plan where
  i : ℕ
  j : ℕ
  k : ℕ
  lines : List ℕ

def Plan.pick (p : Plan) (n : ℕ) := p.lines[n]?.getD 0

structure Program where
  factors : List Axial.Masks.Factor
  ops : List ℕ
  last : Plan

def base (z : Price) : Pair := ⟨0,z,z⟩

variable (b : Book) (M : Market) (D : Table) (h : ℝ)

def Safe (r : Pair) : Prop :=
  ∃ a c, M.Valid b r.x a ∧ M.Valid b r.y c ∧
    Earn M.V h (board M D) (sites r.mask) 1 a ∧
    Earn M.V h (board M D) (sites r.mask) 2 c

lemma base_ok {z : Price} (hz : M.Valid b z h) : Safe b M D h (base z) := by
  have e : sites 0 = ∅ := by ext; simp [Axial.Masks.mem]
  refine ⟨_,_,hz,hz,?_⟩
  simpa only [base,e] using initial M.V (board M D) hz.pos

def step (i k : ℕ) (r : Pair) : Price × Price :=
  match D.atSite i with
  | .bit j =>
    let v := ratio b j
    (Axial.line b k (v*r.y) (r.x+v),Axial.line b k (v*r.x) r.y)
  | .unit => (Axial.line b k (N 2*r.y) (r.x+N 2),triple b k r.x r.y)
  | .trit _ => (N 1,N 1)

def ready (i : ℕ) (r : Pair) : Prop :=
  i < 63 ∧ r.mask.testBit i = false ∧
    (match D.atSite i with | .trit _ => false | _ => true) = true

instance (i r) : Decidable (ready D i r) := by unfold ready; infer_instance

def add (i k : ℕ) (r : Pair) : Pair :=
  ⟨r.mask ||| 2^i,(step b D i k r).1,(step b D i k r).2⟩

lemma add_ok {r : Pair} (hr : Safe b M D h r) {i : ℕ} (hi : ready D i r) (k : ℕ) :
    Safe b M D h (add b D i k r) := by
  obtain ⟨a,c,ha,hc,X,Y⟩ := hr
  have hj : i ∉ sites r.mask := fun g => Bool.false_ne_true
    (hi.2.1.symm.trans (Axial.Masks.mem.mp g).2)
  unfold Safe add
  dsimp only
  rw [Axial.Masks.append hi.1]
  cases e : D.atSite i with
  | bit j =>
    have t : (board M D i).trit = false := by simp [board,e,Axial.Masks.Factor.site]
    have v : (board M D i).weight = (M.t j).v := by simp [board,e,Axial.Masks.Factor.site]
    have u := oddBit X Y hj t
    have w := evenBit X Y hj t
    rw [v] at u w
    have x := M.vratio b j
    simp only [step,e]
    exact ⟨_,_,line_ok b M k (x.mul hc) (ha.add x),line_ok b M k (x.mul ha) hc,u,w⟩
  | unit =>
    have t : (board M D i).trit = true := by simp [board,e,Axial.Masks.Factor.site]
    have v : (board M D i).weight = 1 := by simp [board,e,Axial.Masks.Factor.site]
    simp only [step,e]
    exact ⟨_,_,line_ok b M k ((M.two b).mul hc) (ha.add (M.two b)),
      triple_ok b M k ha hc,oddTrit X Y hj t v,evenTrit X Y hj t v⟩
  | trit j => simp [ready,e] at hi

def read (s : History Pair) (u : ℕ) :=
  let r := s.get (u % 16384)
  let i := (u >>> 14) % 32
  if ready D i r then add b D i (u >>> 19) r else r

def execute (s : History Pair) (u : ℕ) : Pair :=
  let x := read b D s (u%2^29)
  let y := read b D s (u >>> 29)
  if x.mask = y.mask then ⟨x.mask,x.x,y.y⟩ else x

variable {b M D h} {s : History Pair}

lemma read_ok (hs : s.Safe (Safe b M D h)) (u : ℕ) : Safe b M D h (read b D s u) := by
  unfold read
  dsimp only
  split
  · exact add_ok _ _ _ _ (hs.get _) (by assumption) _
  · exact hs.get _

lemma execute_ok (hs : s.Safe (Safe b M D h)) (u : ℕ) :
    Safe b M D h (execute b D s u) := by
  unfold execute
  dsimp only
  split
  next e =>
    obtain ⟨a,_,ha,_,X,_⟩ := read_ok hs (u%2^29)
    obtain ⟨_,c,_,hc,_,Y⟩ := read_ok hs (u >>> 29)
    rw [← e] at Y
    exact ⟨a,c,ha,hc,X,Y⟩
  · exact read_ok hs _

end Shannon.Axial.Wave.Masks
