module

public import Shannon.Covariance

@[expose] public section

namespace Shannon
open Set

def Exact.squareMean (x y : Exact) := (x*x+x*y+y*y)/3

namespace Face
variable (x y : Face)

/-- The two faces are the arguments of a price function at the
beginning and end of a panel. -/
def rowVariance :=
  max (x.rowL.squareMean y.rowL) (x.rowR.squareMean y.rowR)

def colVariance :=
  max (x.colL.squareMean y.colL) (x.colR.squareMean y.colR)

noncomputable section
def point (v u t) := blend t (x.eval v u) (y.eval v u)

lemma squareMean (a b : Exact) :
    mean (fun t => (blend t a.real b.real)^2) = (a.squareMean b).real := by
  simp_rw [show ∀ t, blend t a.real b.real = a.real+(b.real-a.real)*t by
    intro t; unfold blend; ring,sq]
  rw [mean.bilinear]
  simp [Exact.squareMean]
  ring

lemma sq_chord {v} (hv : v ∈ Icc (0:ℝ) 1) (a b) :
    (blend v a b)^2 ≤ blend v (a^2) (b^2) := by
  rw [blend_square]
  exact le_add_of_nonneg_right (spread_pos hv a b)

lemma sq_bound (a b c d : Exact) {u} (hu : u ∈ Icc (0:ℝ) 1) :
    mean (fun t => (blend t (blend u a.real b.real) (blend u c.real d.real))^2) ≤
      (max (a.squareMean c) (b.squareMean d)).real := by
  simp_rw [blend_swap _ u a.real b.real]
  rw [Exact.real_max,← squareMean,← squareMean]
  refine le_trans ?_ (blend_upper hu (le_max_left _ _) (le_max_right _ _))
  rw [← mean.mix _ (by fun_prop) (by fun_prop)]
  exact mean.mono (by fun_prop) (by fun_prop) (fun _ _ => sq_chord hu _ _)

lemma rows {u} (hu : u ∈ Icc (0:ℝ) 1) :
    mean (fun t => (x.point y 0 u t - x.point y 1 u t)^2) ≤ (x.rowVariance y).real := by
  simp only [point,eval,blend_zero,blend_one]
  simp_rw [← neg_sub (blend _ (blend u x.c.real _ ) _),neg_sq,← blend_sub]
  simpa only [rowL,rowR,rowVariance,Exact.real_sub] using sq_bound x.rowL x.rowR y.rowL y.rowR hu

lemma cols {v} (hv : v ∈ Icc (0:ℝ) 1) :
    mean (fun t => (x.point y v 0 t - x.point y v 1 t)^2) ≤ (x.colVariance y).real := by
  simp only [point,eval,blend_zero,blend_one]
  simp_rw [← neg_sub (blend _ (blend v x.b.real _) _),neg_sq,← blend_sub]
  simpa only [colL,colR,colVariance,Exact.real_sub] using sq_bound x.colL x.colR y.colL y.colR hv

lemma between_v (v u t) :
    x.point y v u t = blend v (x.point y 0 u t) (x.point y 1 u t) := by
  simp only [point,eval,blend_zero,blend_one]; exact blend_swap _ _ _ _ _ _

lemma between_u (v u t) :
    x.point y v u t = blend u (x.point y v 0 t) (x.point y v 1 t) := by
  simp only [point,eval,blend_zero,blend_one]
  rw [blend_swap v u,blend_swap v u,blend_swap t u]

lemma point_lower {x y} (hx : (const (-1/2)).lt x) (hy : (const (-1/2)).lt y)
    {v u t} (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    -0.5 ≤ x.point y v u t := by
  apply blend_lower ht
  · have hh := strict hv hu hx
    rw [eval_const] at hh
    norm_num at hh ⊢; exact hh.le
  have hh := strict hv hu hy
  rw [eval_const] at hh
  norm_num at hh ⊢; exact hh.le

end
end Face
end Shannon
