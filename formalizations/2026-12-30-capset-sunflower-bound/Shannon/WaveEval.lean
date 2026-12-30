module

public import Shannon.WaveCode

@[expose] public section

/-!
# Charging a signed program

The mask at the chosen output determines the physical cost. The last
three ordered contacts are paid for separately.
-/

namespace Shannon.Axial.Wave.Masks
open Tensor Target Tangent
open Shannon.Axial.Masks (Table sites board discount)

variable (b : Book) (M : Market)

def close (D : Table) (p : Plan) (r : Pair) :=
  let u := ratio b p.i
  let v := ratio b p.j
  let w := ratio b p.k
  let t := Axial.line b (p.pick 0) (w*r.y) (r.x+w)
  let l := Axial.line b (p.pick 2) (v*t) (Axial.line b (p.pick 1) (w*r.x) r.y+v)
  let z := Axial.line b (p.pick 5) (w*Axial.line b (p.pick 3) (v*r.x) r.y)
    (Axial.line b (p.pick 4) (v*r.y) r.x+w)
  Axial.line b (p.pick 6) (u*l) (z+u) * Y b p.i * Y b p.j * Y b p.k * discount b D r.mask 32

lemma close_ok {D : Table} {h : ℝ} {r : Pair} (p : Plan) (hh : 0 < h) (hr : Safe b M D h r) :
    M.Valid b (close b D p r) (A M.V 1 h h) := by
  obtain ⟨a,c,ha,hc,X,Z⟩ := hr
  have u := M.vratio b p.i
  have v := M.vratio b p.j
  have w := M.vratio b p.k
  have t := line_ok b M (p.pick 0) (w.mul hc) (ha.add w)
  have l := line_ok b M (p.pick 2) (v.mul t) ((line_ok b M (p.pick 1) (w.mul ha) hc).add v)
  have z := line_ok b M (p.pick 5) (w.mul (line_ok b M (p.pick 3) (v.mul ha) hc))
    ((line_ok b M (p.pick 4) (v.mul hc) ha).add w)
  have a := line_ok b M (p.pick 6) (u.mul l) (z.add u)
  have y := ((a.mul (M.y b p.i)).mul (M.y b p.j)).mul (M.y b p.k)
  exact (y.mul (Axial.Masks.discount_ok b M D r.mask 32)).mono
    (ending (M.t p.i) (M.t p.j) (M.t p.k) hh X Z)

def run (p : Program) (h : Price) :=
  let D : Table := ⟨p.factors,0,0⟩
  let s := p.ops.foldl (fun a u => a.push (execute b D a u)) (History.nil (base h))
  close b D p.last (s.get 0)

lemma run_ok (p : Program) {h : Price} {x : ℝ} (hx : M.Valid b h x) :
    M.Valid b (run b p h) (A M.V 1 x x) := by
  let D : Table := ⟨p.factors,0,0⟩
  have s := (History.safe_nil (base_ok b M D x hx)).run (execute b D) execute_ok p.ops
  exact close_ok b M p.last hx.pos (s.get 0)

end Shannon.Axial.Wave.Masks
