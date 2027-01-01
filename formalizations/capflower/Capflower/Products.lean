module

public import Capflower.Sections

@[expose] public section

/-!
# Supporting lines on the three sections of the four-coordinate product
-/

namespace Shannon.Capflower
open Tensor Target Tangent Axial

variable (b : Book) (M : Market)

def quadRow (i j k l q s t : ℕ) :=
  let w := TA b i * TA b j * TA b k
  let m := TB b i * TA b j * TA b k
  let n := TA b i * (TB b j * TA b k + TA b j * TB b k)
  let h := TA b l
  let f := TB b l
  let u := support b q (N 2*(w*h+m*h+n*f)) (N 2*w*(N 2*h+f))
  let v := support b s (N 2*(w*h)+(m+n)*(h+f)) (N 3*w*(h+f))
  triple b t v u

lemma quadRow_ok (i j k l q s t : ℕ) :
    M.Valid b (quadRow b i j k l q s t) 1 := by
  have w := ((M.trA b i).mul (M.trA b j)).mul (M.trA b k)
  have m := ((M.trB b i).mul (M.trA b j)).mul (M.trA b k)
  have n := (M.trA b i).mul (((M.trB b j).mul (M.trA b k)).add ((M.trA b j).mul (M.trB b k)))
  have h := M.trA b l
  have f := M.trB b l
  have u := ((M.two b).mul (((w.mul h).add (m.mul h)).add (n.mul f))).support
    (((M.two b).mul w).mul (((M.two b).mul h).add f)) q
  have a := M.num b (by decide : 0 < 3)
  rw [Nat.cast_ofNat] at a
  have v := (((M.two b).mul (w.mul h)).add ((m.add n).mul (h.add f))).support
    ((a.mul w).mul (h.add f)) s
  apply (triple_ok b M t v u).mono
  exact (Quad.bound M.V (M.tr i).ap (M.tr i).bp (M.tr j).ap (M.tr j).bp
    (M.tr k).ap (M.tr k).bp h.pos f.pos).trans_eq (by
    rw [(M.tr i).unit,(M.tr j).unit,(M.tr k).unit,(M.tr l).unit,one_mul,one_mul,one_mul])

end Shannon.Capflower
