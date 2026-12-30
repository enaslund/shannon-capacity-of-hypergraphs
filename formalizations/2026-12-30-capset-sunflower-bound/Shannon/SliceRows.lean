module

public import Shannon.BasisRows
public import Shannon.LinePrice
public import Shannon.SliceProjected

@[expose] public section

/-!
# Prices for a projected ternary section

The two binary coordinates in a projected section may use different
contacts. Further ordered factors use the two-arm recursion.
-/

namespace Shannon.Axial.Slice
open Tensor Target Tangent

variable (b : Book)

def projected (i j l r : ℕ) (m c : Price) : Axes.State :=
  let v := ratio b i
  let w := ratio b j
  let h := N 8+v*w
  let x := m*(N 64+N 32*(v+w)+N 48*v*w)+N 8*c*(v+w)
  let y := m*(N 32+N 48*(v+w)+N 24*v*w)+c*h
  let p := support b l x y
  let q := support b r (x+c*h) y
  ⟨N 2*m*h,p,q,q,p,q,q,N 1⟩

def sectionPrice (i j l r : ℕ) (rs : List Axes.Round) (m c : Price) :=
  Axes.finish b (projected b i j l r m c) rs * (Y b i * Y b j * Price.inverse (ref b) 3 ^ 5)

variable (M : Market)

private lemma same {x : ℝ} (hx : 0 < x) : M.Valid b (N 1) (x/x) := by
  rw [div_self hx.ne']
  exact M.one b

set_option maxHeartbeats 1200000 in
private lemma projected_ok (i j l r : ℕ) {m c : Price} {a z : ℝ}
    (hm : M.Valid b m a) (hc : M.Valid b c z) :
    let v := (M.t i).v
    let w := (M.t j).v
    let k := Binary.s M.V v * Binary.s M.V w * (capacity C3 ^ 5 * K M.V a a z)
    Axes.Sound b M k (projected b i j l r m c) k
      (fun t => if t = 0 then 2*a*Projected.base v w
        else S M.V (Projected.upper v w a z t) (Projected.lower v w a z)) := by
  have v := M.vratio b i
  have w := M.vratio b j
  have h := Projected.start M.V v.pos w.pos hm.pos hc.pos
  have hp := Trit.pos M.V hm.pos a z
  have hq := mul_pos (pow_pos (M.gamma b).pos 5) hp
  have hk := mul_pos (mul_pos (one_div_pos.mpr (M.t i).yp) (one_div_pos.mpr (M.t j).yp)) hq
  dsimp only
  rw [(M.t i).bill,(M.t j).bill] at h ⊢
  have n8 : M.Valid b (N 8) 8 := by simpa using M.num b (by decide : 0 < 8)
  have n24 : M.Valid b (N 24) 24 := by simpa using M.num b (by decide : 0 < 24)
  have n32 : M.Valid b (N 32) 32 := by simpa using M.num b (by decide : 0 < 32)
  have n48 : M.Valid b (N 48) 48 := by simpa using M.num b (by decide : 0 < 48)
  have n64 : M.Valid b (N 64) 64 := by simpa using M.num b (by decide : 0 < 64)
  have e := n8.add (v.mul w)
  have t := hc.mul e
  have x := (hm.mul ((n64.add (n32.mul (v.add w))).add ((n48.mul v).mul w))).add
    ((n8.mul hc).mul (v.add w))
  have y := (hm.mul ((n32.add (n48.mul (v.add w))).add ((n24.mul v).mul w))).add t
  have p := x.support y l
  have q := (x.add t).support y r
  refine ⟨.finite h,((M.two b).mul hm).mul e,?_,q,q,?_,q,q,hk,same b M hk⟩ <;>
    (change M.Valid b _ (S M.V (_ + (0 : ℝ)) _)
     rw [add_zero]
     exact p)

theorem section_ok (i j l r : ℕ) (rs : List Axes.Round) {m c : Price} {a z : ℝ}
    (hm : M.Valid b m a) (hc : M.Valid b c z) :
    M.Valid b (sectionPrice b i j l r rs m c) (K M.V a a z) := by
  have h := Axes.finish_ok b M rs (projected_ok b M i j l r hm hc)
  apply (h.mul (((M.y b i).mul (M.y b j)).mul ((M.gammaInv b).pow 5))).mono
  rw [(M.t i).bill,(M.t j).bill]
  have hg := (M.gamma b).pos
  have hy := (M.t i).yp
  have hz := (M.t j).yp
  exact le_of_eq (by field_simp)

end Shannon.Axial.Slice
