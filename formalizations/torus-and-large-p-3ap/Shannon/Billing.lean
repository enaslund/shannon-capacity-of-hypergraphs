module

public import Shannon.Curves

@[expose] public section

/-!
# Multiplication by the first fee

The fee may change quickly across the row. Integrate its product with
an affine minorant at the two endpoints, before interpolating.
-/

namespace Shannon
open Set

namespace Face

def swing (x : Face) :=
  max (max x.rowL (-x.rowL)) (max x.rowR (-x.rowR))

lemma variation (x : Face) {u} (hu : u ∈ Icc (0:ℝ) 1) :
    |x.eval 1 u - x.eval 0 u| ≤ x.swing.real := by
  simp only [swing,rowL,rowR,Exact.real_max,Exact.real_neg,Exact.real_sub,eval,
    blend_zero,blend_one,← blend_sub]
  rw [abs_le]
  constructor
  · apply blend_lower hu <;> rw [neg_le] <;> simp
  apply blend_upper hu <;> simp

lemma between (x : Face) (v u) :
    x.eval v u = blend v (x.eval 0 u) (x.eval 1 u) := by simp [eval]

end Face

namespace Table
variable (G : Table) (k : Exact) (x y : Face)

def linear (a b u v : Exact) := a*G.average u v+(b-a)*G.moment u v

def bill : Curve :=
  let lo := G.linear x.a x.b y.a y.b
  let hi := G.linear x.c x.d y.c y.d
  let d := x.upper*G.toll k
  ⟨⟨lo-d,hi-d⟩,13/10*x.swing*y.swing+x.upper*k*y.swing^2⟩

noncomputable section
variable {G k x y} (h : G.Smooth k)
include h

lemma Smooth.linear (a b u v : Exact) :
    (G.linear a b u v).real = mean (fun t =>
      blend t a.real b.real * G.spline.val (blend t u.real v.real)) := by
  simp_rw [show ∀ t, blend t a.real b.real = a.real+(b.real-a.real)*t from by
    intro t; unfold blend; ring]
  rw [mean.lin (by fun_prop),G.spline.mean_val,G.spline.mean_moment]
  simp [Table.linear,h.toValid.average,h.moment]

lemma Smooth.bill_chord (hx : (0:Face).le x) (hy : (Face.const (-1/2)).lt y)
    {v u} (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    blend v (x.eval 0 u * G.spline.val (y.eval 0 u)) (x.eval 1 u * G.spline.val (y.eval 1 u)) ≤
    x.eval v u * G.spline.val (y.eval v u) +
      (x.upper.real*G.spline.tolerance k.real+weight v*(1.3*x.swing.real*y.swing.real +
        x.upper.real*k.real*y.swing.real^2)) := by
  have hx₀ : 0 ≤ x.eval v u := by simpa using Face.mono hv hu hx
  have hy₀ (t) (ht : t ∈ Icc (0:ℝ) 1) : -0.5 ≤ y.eval t u := by
    have he := Face.strict ht hu hy
    rw [Face.eval_const] at he
    norm_num at he ⊢; exact he.le
  have hp := h.cur.bound h.inc h.pos hv (hy₀ 0 (by simp)) (hy₀ 1 (by simp))
  unfold defect at hp
  rw [← Face.between] at hp
  have hs : spread v (y.eval 0 u) (y.eval 1 u) ≤ weight v*y.swing.real^2 := by
    apply mul_le_mul_of_nonneg_left _ (weight_pos hv)
    rw [← sq_abs,abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (y.variation hu) 2
  have hh := mul_le_mul (hp.trans (add_le_add (mul_le_mul_of_nonneg_left hs h.pos) le_rfl))
    (x.top hv hu) hx₀ ((h.error_pos hv _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left hs h.pos) le_rfl))
  have hz : (x.eval 1 u - x.eval 0 u)*(G.spline.val (y.eval 1 u)-G.spline.val (y.eval 0 u)) ≤
      1.3*x.swing.real*y.swing.real := by
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm 1.3,mul_assoc]
    exact mul_le_mul (x.variation hu) ((h.lipschitz _ _).trans
      (mul_le_mul_of_nonneg_left (y.variation hu) (by norm_num))) (abs_nonneg _)
      ((abs_nonneg _).trans (x.variation hu))
  have hd := defect_mul v (x.eval 0 u) (x.eval 1 u)
    (G.spline.val (y.eval 0 u)) (G.spline.val (y.eval 1 u))
  rw [← x.between] at hd
  have hc := mul_le_mul_of_nonneg_left hz (weight_pos hv)
  unfold weight at *
  linarith only [hd,hh,hc]

lemma Smooth.bill (hx : (0:Face).le x) (hy : (Face.const (-1/2)).lt y)
    {v} (hv : v ∈ Icc (0:ℝ) 1) :
    (G.bill k x y).eval v ≤ mean (fun u => x.eval v u * G.spline.val (y.eval v u)) := by
  have ht := mean.chord v (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ hu => h.bill_chord hx hy hv hu)
  simp only [Table.bill,Curve.eval,Edge.eval,Exact.real_sub,Exact.real_mul,real_toll,
    Exact.real_add,Exact.real_div,Exact.real_lit,Exact.real_pow,h.linear]
  simp only [Face.eval,blend_zero,blend_one] at ht ⊢
  norm_num at ht ⊢
  unfold blend at *
  linarith only [ht]

end
end Table

end Shannon

