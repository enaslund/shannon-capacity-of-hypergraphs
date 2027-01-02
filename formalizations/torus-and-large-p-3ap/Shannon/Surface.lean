module

public import Shannon.MeanSquare

@[expose] public section

/-! # Simultaneous interpolation of a family of integrals -/

namespace Shannon
open Set

structure Curves where
  left : Exact
  right : Exact
  toll : Exact

@[fun_prop] lemma Face.point_cont (x y : Face) (z u : ℝ) :
    Continuous (fun t => x.point y z u t) := by unfold Face.point; fun_prop

namespace Curves
variable (C : Curves) (x x' y y' p : Face)

def estimate : Patch :=
  ⟨p,C.left*x.rowVariance x'+C.right*y.rowVariance y',
     C.left*x.colVariance x'+C.right*y.colVariance y',2*C.toll⟩

noncomputable section
structure For (f : ℝ → ℝ → ℝ) : Prop where
  fst : 0 ≤ C.left.real
  snd : 0 ≤ C.right.real
  cont : Continuous (Function.uncurry f)
  chord : ∀ {v}, v ∈ Icc (0:ℝ) 1 → ∀ {a b c d : ℝ},
    -0.5 ≤ a → -0.5 ≤ b → -0.5 ≤ c → -0.5 ≤ d →
    blend v (f a c) (f b d) ≤ f (blend v a b) (blend v c d) +
      (weight v*(C.left.real*(a-b)^2+C.right.real*(c-d)^2)+C.toll.real)

namespace For
variable {C x x' y y' p} {f : ℝ → ℝ → ℝ} (h : C.For f)

include h

lemma comp {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => f (a t) (b t) := h.cont.comp (ha.prodMk hb)

lemma integrate {a b c d : ℝ → ℝ} {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, -0.5 ≤ a t ∧ -0.5 ≤ b t ∧ -0.5 ≤ c t ∧ -0.5 ≤ d t)
    {X Y : ℝ} (hx : mean (fun t => (a t-b t)^2) ≤ X) (hy : mean (fun t => (c t-d t)^2) ≤ Y) :
    blend v (mean (fun t => f (a t) (c t))) (mean (fun t => f (b t) (d t))) ≤
      mean (fun t => f (blend v (a t) (b t)) (blend v (c t) (d t))) +
        (weight v*(C.left.real*X+C.right.real*Y)+C.toll.real) := by
  rw [← mean.mix _ (h.comp ha hc) (h.comp hb hd)]
  let g (t) := f (blend v (a t) (b t)) (blend v (c t) (d t))
  have hg : Continuous g := h.comp (by fun_prop) (by fun_prop)
  let A (t) := C.left.real*(a t-b t)^2
  let B (t) := C.right.real*(c t-d t)^2
  have hl : Continuous A := by unfold A; fun_prop
  have hr : Continuous B := by unfold B; fun_prop
  let e (t) := weight v*(A t+B t)+C.toll.real
  have he : Continuous e := by unfold e; fun_prop
  refine le_trans ?_ (le_trans (le_of_eq (mean.add hg he)) (add_le_add le_rfl ?_))
  · apply mean.mono (blend_cont continuous_const (h.comp ha hc) (h.comp hb hd))
      (hg.add he)
    intro t ht
    have hh := hz t ht
    exact h.chord hv hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  unfold e
  rw [mean.add (by fun_prop) continuous_const,mean.constant,mean.mul,mean.add hl hr]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (weight_pos hv)
  unfold A B
  rw [mean.mul,mean.mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx h.fst) (mul_le_mul_of_nonneg_left hy h.snd)

lemma bound (hx : (Face.const (-1/2)).lt x) (hx' : (Face.const (-1/2)).lt x')
    (hy : (Face.const (-1/2)).lt y) (hy' : (Face.const (-1/2)).lt y')
    (hp : ∀ i j, (p.get i j).real ≤
      mean (fun t => f (blend t (x.get i j).real (x'.get i j).real)
        (blend t (y.get i j).real (y'.get i j).real)))
    {v u} (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (C.estimate x x' y y' p).eval v u ≤
      mean (fun t => f (x.point x' v u t) (y.point y' v u t)) := by
  let G (v u : ℝ) := mean (fun t => f (x.point x' v u t) (y.point y' v u t))
  let Q : Patch := C.estimate x x' y y' p
  have hv₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hv₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have left (z) (hz : z ∈ Icc (0:ℝ) 1) :
      blend u (G z 0) (G z 1) ≤ G z u+(weight u*Q.cols.real+C.toll.real) := by
    have hh := h.integrate hu (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t ht => ⟨Face.point_lower hx hx' hz hv₀ ht,Face.point_lower hx hx' hz hv₁ ht,
        Face.point_lower hy hy' hz hv₀ ht,Face.point_lower hy hy' hz hv₁ ht⟩)
      (x.cols x' hz) (y.cols y' hz)
    simp only [Q,estimate,Exact.real_add,Exact.real_mul]
    simpa only [← Face.between_u] using hh
  have right :
      blend v (G 0 u) (G 1 u) ≤ G v u+(weight v*Q.rows.real+C.toll.real) := by
    have hh := h.integrate hv (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t ht => ⟨Face.point_lower hx hx' hv₀ hu ht,Face.point_lower hx hx' hv₁ hu ht,
        Face.point_lower hy hy' hv₀ hu ht,Face.point_lower hy hy' hv₁ hu ht⟩)
      (x.rows x' hu) (y.rows y' hu)
    simp only [Q,estimate,Exact.real_add,Exact.real_mul]
    simpa only [← Face.between_v] using hh
  have goal : p.eval v u ≤ blend v (blend u (G 0 0) (G 0 1)) (blend u (G 1 0) (G 1 1)) := by
    apply blend_le hv <;> apply blend_le hu
    · simpa [G,Face.point,Face.eval,Corners.get] using hp false false
    · simpa [G,Face.point,Face.eval,Corners.get] using hp false true
    · simpa [G,Face.point,Face.eval,Corners.get] using hp true false
    simpa [G,Face.point,Face.eval,Corners.get] using hp true true
  have hh := goal.trans (blend_le hv (left 0 hv₀) (left 1 hv₁))
  rw [blend_add,blend_same] at hh
  change p.eval v u - (weight v*Q.rows.real + weight u*Q.cols.real + (2*C.toll).real) ≤ G v u
  rw [Exact.real_mul,Exact.real_lit]
  push_cast
  linarith only [hh,right]

end For
end
end Curves
end Shannon
