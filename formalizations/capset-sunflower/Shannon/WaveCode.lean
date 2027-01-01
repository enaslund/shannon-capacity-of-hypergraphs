module

public import Shannon.WaveMasks
public import Shannon.History
public import Shannon.ParityTable

@[expose] public section

/-!
# Verifying and pricing a signed comparison

Choose opposite orders for the last two positions in the two
children. Their compressed supports are disjoint, allowing a final
copy of the center on the doubled letter.
-/

noncomputable section
namespace Shannon.Axial.Wave.Masks
open Tensor Target Region Tangent

variable {V : Global cap} {h a c : ℝ} {D : Parity.Board} {J : Parity.Mask}

def finalThree {D : Parity.Board} {J : Parity.Mask} (i j k : Contact V) (a c : ℝ) :=
  let u := S V (k.v * c) (a + k.v)
  let v := S V (k.v * a) c
  let left := S V (j.v * u) (v + j.v)
  let right := S V (k.v * S V (j.v * a) c) (S V (j.v * c) a + k.v)
  S V (i.v * left) (right + i.v) * i.y * j.y * k.y * (Parity.bill V D J)⁻¹

theorem ending (i j k : Contact V) (hh : 0 < h)
    (X : Earn V h D J 1 a) (Y : Earn V h D J 2 c) :
    finalThree (D := D) (J := J) i j k a c ≤ A V 1 h h := by
  have u := Board.Earn.insertBit Y X (by decide) one_pos k.vp
  have v := Board.Earn.ordered X Y k.vp
  have l := u.insertBit v (by decide) one_pos j.vp
  have r := ((Board.Earn.ordered X Y j.vp).insertBit (Board.Earn.ordered Y X j.vp)
    (by decide) one_pos k.vp).swap
  have g := l.insertBit r (by decide) one_pos i.vp
  obtain ⟨cost⟩ := payment V D J hh
  have e := ((Cost.ordered i).product ((Cost.ordered j).product
    ((Cost.ordered k).product cost))).bound g
  have hb : 0 < Parity.bill V D J :=
    Finset.prod_pos fun _ _ => Parity.fee_pos _ _
  unfold finalThree
  simp only [mul_one] at e
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right e i.yp.le) j.yp.le) k.yp.le) (inv_nonneg.mpr hb.le)) ?_
  exact le_of_eq (by have := i.yp; have := j.yp; have := k.yp; field_simp)

end Shannon.Axial.Wave.Masks
end

/-!
## Checking the two signed estimates on each mask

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

def base (z : Price) : Pair := ⟨0, z, z⟩

variable (b : Book) (M : Market) (D : Table) (h : ℝ)

def Safe (r : Pair) : Prop :=
  ∃ a c, M.Valid b r.x a ∧ M.Valid b r.y c ∧
    Earn M.V h (board M D) (sites r.mask) 1 a ∧
    Earn M.V h (board M D) (sites r.mask) 2 c

lemma base_ok {z : Price} (hz : M.Valid b z h) : Safe b M D h (base z) := by
  have e : sites 0 = ∅ := by ext; simp [Axial.Masks.mem]
  refine ⟨_, _, hz, hz, ?_⟩
  simpa only [base, e] using initial M.V (board M D) hz.pos

def step (i k : ℕ) (r : Pair) : Price × Price :=
  match D.atSite i with
  | .bit j =>
    let v := ratio b j
    (Axial.line b k (v * r.y) (r.x + v), Axial.line b k (v * r.x) r.y)
  | .unit => (Axial.line b k (N 2 * r.y) (r.x + N 2), triple b k r.x r.y)
  | .trit _ => (N 1, N 1)

def ready (i : ℕ) (r : Pair) : Prop :=
  i < 63 ∧ r.mask.testBit i = false ∧
    (match D.atSite i with | .trit _ => false | _ => true) = true

instance (i r) : Decidable (ready D i r) := by unfold ready; infer_instance

def add (i k : ℕ) (r : Pair) : Pair :=
  ⟨r.mask ||| 2 ^ i, (step b D i k r).1, (step b D i k r).2⟩

lemma add_ok {r : Pair} (hr : Safe b M D h r) {i : ℕ} (hi : ready D i r) (k : ℕ) :
    Safe b M D h (add b D i k r) := by
  obtain ⟨a, c, ha, hc, X, Y⟩ := hr
  have hj : i ∉ sites r.mask := fun g => Bool.false_ne_true
    (hi.2.1.symm.trans (Axial.Masks.mem.mp g).2)
  unfold Safe add
  dsimp only
  rw [Axial.Masks.append hi.1]
  cases e : D.atSite i with
  | bit j =>
    have t : (board M D i).trit = false := by simp [board, e, Axial.Masks.Factor.site]
    have v : (board M D i).weight = (M.t j).v := by simp [board, e, Axial.Masks.Factor.site]
    have u := oddBit X Y hj t
    have w := evenBit X Y hj t
    rw [v] at u w
    have x := M.vratio b j
    simp only [step, e]
    exact ⟨_, _, line_ok b M k (x.mul hc) (ha.add x), line_ok b M k (x.mul ha) hc, u, w⟩
  | unit =>
    have t : (board M D i).trit = true := by simp [board, e, Axial.Masks.Factor.site]
    have v : (board M D i).weight = 1 := by simp [board, e, Axial.Masks.Factor.site]
    simp only [step, e]
    exact ⟨_, _, line_ok b M k ((M.two b).mul hc) (ha.add (M.two b)),
      triple_ok b M k ha hc, oddTrit X Y hj t v, evenTrit X Y hj t v⟩
  | trit j => simp [ready, e] at hi

def read (s : History Pair) (u : ℕ) :=
  let r := s.get (u % 16384)
  let i := (u >>> 14) % 32
  if ready D i r then add b D i (u >>> 19) r else r

def execute (s : History Pair) (u : ℕ) : Pair :=
  let x := read b D s (u % 2 ^ 29)
  let y := read b D s (u >>> 29)
  if x.mask = y.mask then ⟨x.mask, x.x, y.y⟩ else x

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
    obtain ⟨a, _, ha, _, X, _⟩ := read_ok hs (u % 2 ^ 29)
    obtain ⟨_, c, _, hc, _, Y⟩ := read_ok hs (u >>> 29)
    rw [← e] at Y
    exact ⟨a, c, ha, hc, X, Y⟩
  · exact read_ok hs _

end Shannon.Axial.Wave.Masks

/-!
## Charging a signed program

The mask at the chosen output determines the physical cost. The last
three ordered contacts are paid for separately. Each instruction uses
29 bits for each of the two estimates. The lowest 14 bits in each half
locate a parent, the next 5 a site, and the last 10 a supporting line.
-/

namespace Shannon.Axial.Wave.Masks
open Tensor Target Tangent
open Shannon.Axial.Masks (Table sites board discount)

variable (b : Book) (M : Market)

def close (D : Table) (p : Plan) (r : Pair) :=
  let u := ratio b p.i
  let v := ratio b p.j
  let w := ratio b p.k
  let t := Axial.line b (p.pick 0) (w * r.y) (r.x + w)
  let l := Axial.line b (p.pick 2) (v * t) (Axial.line b (p.pick 1) (w * r.x) r.y + v)
  let z := Axial.line b (p.pick 5) (w * Axial.line b (p.pick 3) (v * r.x) r.y)
    (Axial.line b (p.pick 4) (v * r.y) r.x + w)
  Axial.line b (p.pick 6) (u * l) (z + u) * Y b p.i * Y b p.j * Y b p.k * discount b D r.mask 63

lemma close_ok {D : Table} {h : ℝ} {r : Pair} (p : Plan) (hh : 0 < h) (hr : Safe b M D h r) :
    M.Valid b (close b D p r) (A M.V 1 h h) := by
  obtain ⟨a, c, ha, hc, X, Z⟩ := hr
  have u := M.vratio b p.i
  have v := M.vratio b p.j
  have w := M.vratio b p.k
  have t := line_ok b M (p.pick 0) (w.mul hc) (ha.add w)
  have l := line_ok b M (p.pick 2) (v.mul t) ((line_ok b M (p.pick 1) (w.mul ha) hc).add v)
  have z := line_ok b M (p.pick 5) (w.mul (line_ok b M (p.pick 3) (v.mul ha) hc))
    ((line_ok b M (p.pick 4) (v.mul hc) ha).add w)
  have a := line_ok b M (p.pick 6) (u.mul l) (z.add u)
  have y := ((a.mul (M.y b p.i)).mul (M.y b p.j)).mul (M.y b p.k)
  exact (y.mul (Axial.Masks.discount_ok b M D r.mask 63)).mono
    (ending (M.t p.i) (M.t p.j) (M.t p.k) hh X Z)

def run (p : Program) (h : Price) :=
  let D : Table := ⟨p.factors, 0, 0⟩
  let s := p.ops.foldl (fun a u => a.push (execute b D a u)) (History.nil (base h))
  close b D p.last (s.get 0)

lemma run_ok (p : Program) {h : Price} {x : ℝ} (hx : M.Valid b h x) :
    M.Valid b (run b p h) (A M.V 1 x x) := by
  let D : Table := ⟨p.factors, 0, 0⟩
  have s := (History.safe_nil (base_ok b M D x hx)).run (execute b D) execute_ok p.ops
  exact close_ok b M p.last hx.pos (s.get 0)

end Shannon.Axial.Wave.Masks
