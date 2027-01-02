module

public import Shannon.RawPay

@[expose] public section

/-! # The price net of a width restriction -/

namespace Shannon
open Set

namespace Face
lemma row_sq (x : Face) {u} (hu : u ∈ Icc (0:ℝ) 1) :
    (x.eval 0 u-x.eval 1 u)^2 ≤ (x.rowVariance x).real := by
  simpa only [point,blend_same,mean.constant] using x.rows x hu

lemma col_sq (x : Face) {v} (hv : v ∈ Icc (0:ℝ) 1) :
    (x.eval v 0-x.eval v 1)^2 ≤ (x.colVariance x).real := by
  simpa only [point,blend_same,mean.constant] using x.cols x hv
end Face

namespace Row

namespace Book
variable (B : Book)

def net (x w : Exact) :=
  let L := max 0 (B.p.L x-w)
  let a := B.p.A x
  B.T.atValue x-(B.T.firstAt (a+L)-B.T.firstAt a-B.R.credit B.p x L)/B.p.c

noncomputable section
namespace Sound
variable {B} (h : B.Sound)
def net (x w) := B.T.spline.val x -
  B.R.real.loss h.law B.T.spline B.p.c.real x (h.law.lost x w)

lemma real_net (x w) : (B.net x w).real = h.net x.real w.real := by
  simp only [Book.net,Exact.real_sub,Exact.real_div,Exact.real_add,Exact.real_max,
    h.table.toValid.atValue,h.table.toValid.firstAt,Formula.real_credit _ _ _ h.params]
  simp [net,Rebate.loss,Rebate.area,law,Law.lost,Law.L,Law.A,Law.b,Law.β,Params.Proper.law]

lemma chord {x y v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Rebate.inputs) (hy : y ∈ Rebate.inputs) (a b : ℝ) :
    blend v (h.net x a) (h.net y b) ≤ h.net (blend v x y) (blend v a b)+
      weight v*(B.K.real+0.26)*(x-y)^2+B.T.spline.tolerance B.K.real := by
  have he := h.table.cur.bound h.table.inc h.table.pos hv hx.1 hy.1
  have ht := h.smooth.interpolate hv hx hy a b
  unfold net
  rw [blend_sub]
  unfold defect at he
  unfold spread weight at *
  linarith only [he,ht]

end Sound
end
end Book

namespace Portion

def net (P : Portion) (B : Book) : Patch :=
  let k := B.K+26/100
  ⟨Corners.zip B.net P.x P.w,k*P.x.rowVariance P.x,k*P.x.colVariance P.x,2*B.T.toll B.K⟩

noncomputable section
variable {B : Book} (h : B.Sound) {P : Portion} {v u : ℝ}

lemma net_bound (b : P.check) (c : P.cut) (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (P.net B).eval v u ≤ P.value h v u := by
  let Y (v u) := h.net (P.x.eval v u) (P.w.eval v u)
  let k := B.K.real+0.26
  let t := B.T.spline.tolerance B.K.real
  have hk : 0 ≤ k := add_nonneg h.table.pos (by norm_num)
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have ho : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have row : blend v (Y 0 u) (Y 1 u) ≤ Y v u+
      weight v*k*(P.x.rowVariance P.x).real+t := by
    have he := h.chord hv (range b c hz hu) (range b c ho hu) (P.w.eval 0 u) (P.w.eval 1 u)
    rw [← Face.between,← Face.between] at he
    exact he.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (P.x.row_sq hu) (mul_nonneg (weight_pos hv) hk))) le_rfl)
  have col (z) (h₀ : z ∈ Icc (0:ℝ) 1) :
      blend u (Y z 0) (Y z 1) ≤ Y z u+(weight u*k*(P.x.colVariance P.x).real+t) := by
    have he := h.chord hu (range b c h₀ hz) (range b c h₀ ho) (P.w.eval z 0) (P.w.eval z 1)
    have hx (x : Face) : blend u (x.eval z 0) (x.eval z 1) = x.eval z u := by
      simp only [Face.across_eq,blend_zero,blend_one]
    rw [hx,hx,add_assoc] at he
    exact he.trans (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (P.x.col_sq h₀) (mul_nonneg (weight_pos hu) hk)) le_rfl))
  have start : Face.eval (Corners.zip B.net P.x P.w) v u =
      blend v (blend u (Y 0 0) (Y 0 1)) (blend u (Y 1 0) (Y 1 1)) := by
    simp only [Y,Face.eval,Corners.zip,h.real_net,blend_zero,blend_one]
  have he := blend_le hv (col 0 hz) (col 1 ho)
  rw [blend_add,blend_same] at he
  have hv₁ : P.value h v u = Y v u := by
    unfold value tax; rw [ite_eq_left c]; rfl
  rw [hv₁,net,Patch.eval,start]
  simp only [Exact.real_mul,Exact.real_add,Exact.real_div,Exact.real_lit,Table.real_toll]
  unfold t k at he row
  norm_num at he row ⊢
  linarith only [he,row]

end
end Portion
end Row
end Shannon
