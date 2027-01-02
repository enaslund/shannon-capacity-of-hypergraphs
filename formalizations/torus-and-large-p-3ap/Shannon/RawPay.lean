module

public import Shannon.Portions

@[expose] public section

/-! # Uncharged parts of an ordinary or upper interval -/

namespace Shannon.Row.Portion
noncomputable section
open Set MeasureTheory Alphabet

variable {A : Register} [regime : Policy] (D : Stage A)
    {P : Portion} {v : ℝ}

def value {B : Book} (P : Portion) (h : B.Sound) (v u : ℝ) :=
  B.T.spline.val (P.x.eval v u)-P.tax h v u

omit regime in
@[fun_prop] lemma continuous {B : Book} (P : Portion) (h : B.Sound) (v) :
    Continuous (P.value h v) := by unfold value; fun_prop

lemma plain_bound (h : P.check) (hv : v ∈ Icc (0:ℝ) 1) (G : Stream)
    (k : ∀ u ∈ Ioo (0:ℝ) 1, P.l.eval v < P.r.eval v →
      D.a*(D.s*A.p.t.real*P.value D.ok.toSound v u+(D.s-1)*bonus.fn (P.x.eval v u)) ≤
        G (P.x.eval v u)) :
    D.a*(P.plain A.toBook).eval v D.s ≤ G.pay (P.l.eval v) (P.r.eval v) := by
  have hl := ordered h hv
  have ht := D.ok.params.tp.1.le
  have hs := zero_le_one.trans D.hs.1
  have ha := D.ha.1.le
  let f y := D.a*(D.s*A.p.t.real*A.T.spline.val y+(D.s-1)*bonus.fn y)
  let g u := -(D.a*D.s*A.p.t.real)*P.tax D.ok.toSound v u
  have hf := ((A.T.spline.continuous.intervalIntegrable (P.l.eval v) (P.r.eval v)
    (μ := volume)).const_mul (D.s*A.p.t.real))
  have hb := bonus_anti.intervalIntegrable (a := P.l.eval v) (b := P.r.eval v) (μ := volume)
  have hg : Continuous g := by unfold g; fun_prop
  have he := G.supplement (f := f) hl ((hf.add (hb.const_mul (D.s-1))).const_mul _) hg
  simp only [x,Edge.eval_tile] at k
  refine le_trans ?_ (he fun u hu hr => le_trans (le_of_eq ?_) (k u hu hr))
  · unfold f g
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hf (hb.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,mean.mul]
    have hd := (P.deduct A.toBook).eval_length (P.r-P.l) hv
    rw [Edge.eval_sub] at hd
    have hi := hd.trans (mul_le_mul_of_nonneg_left (discount D.ok.toSound h hv) (sub_nonneg.mpr hl))
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add (area D.ok.toSound P hv) hi)
      (mul_nonneg (mul_nonneg ha hs) ht)
    have h₂ := mul_le_mul_of_nonneg_left (allowance_le hv hl) (mul_nonneg ha (sub_nonneg.mpr D.hs.1))
    simp only [plain,Revenue.eval,Curve.eval_smul,Curve.eval_add]
    linarith only [h₁,h₂]
  simp only [f,g,value,x,Edge.eval_tile]
  ring

end
end Shannon.Row.Portion
