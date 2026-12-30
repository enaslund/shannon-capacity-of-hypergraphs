module

public import Shannon.WaveInsert
public import Shannon.LinePrice

@[expose] public section

/-!
# The final three ordered positions of a signed comparison

Choose opposite orders for the last two positions in the two
children. Their compressed supports are disjoint, allowing a final
copy of the center on the doubled letter.
-/

noncomputable section
namespace Shannon.Axial.Wave.Masks
open Tensor Target Region Tangent

variable {V : Global cap} {h a c : ℝ} {D : Parity.Board} {J : Parity.Mask}

def finalThree {D : Parity.Board} {J : Parity.Mask} (i j k : Contact V) (a c : ℝ) :=
  let u := S V (k.v*c) (a+k.v)
  let v := S V (k.v*a) c
  let left := S V (j.v*u) (v+j.v)
  let right := S V (k.v*S V (j.v*a) c) (S V (j.v*c) a+k.v)
  S V (i.v*left) (right+i.v) * i.y * j.y * k.y * (Parity.bill V D J)⁻¹

set_option maxHeartbeats 900000 in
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
