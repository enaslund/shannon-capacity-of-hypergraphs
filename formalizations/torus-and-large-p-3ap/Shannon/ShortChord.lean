module

public import Shannon.FirstCharge

@[expose] public section

/-!
# Passing from the knots to every short row

Only the upper endpoint of the ordinary integral contributes a
positive chord error. The lower endpoint contributes with the
opposite sign by monotonicity.
-/

namespace Shannon
noncomputable section
open Set

lemma Spline.area (f : Spline) (a b) :
    (∫ t in a..b, f.val t) = f.integral 1 b - f.integral 1 a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f.integral 1)
    (fun r _ => f.derive 0 r) (f.continuous.intervalIntegrable _ _)

namespace Row

namespace Pattern
variable {p : Law} (P : Pattern p)

def front (x t) := P.tax x (p.A x+3*p.d*t)

@[fun_prop] lemma front_cont (x) : Continuous (P.front x) := by
  unfold front; fun_prop

lemma row_eq (x) : P.rowPay x = P.f.integral 1 (p.b x-3*p.D)-P.f.integral 1 (p.A x) -
    3*p.d*mean (P.front x) + P.paid x := by
  rw [rowPay,Spline.area,← mean.change,add_sub_cancel_left]
  have he (t) : blend t (p.A x) (p.A x+3*p.d) = p.A x+3*p.d*t := by unfold blend; ring
  simp only [he]; rfl

end Pattern

namespace Book.Sound
variable {B : Book} (h : B.Sound) (e : Raise)
variable {x y v : ℝ}

lemma front_chord (m : h.law.Suitable) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-0.5:ℝ) 0) (hy : y ∈ Icc (-0.5:ℝ) 0) :
    mean ((h.pattern e).front (blend v x y)) ≤
      blend v (mean ((h.pattern e).front x)) (mean ((h.pattern e).front y))+
        0.26*h.law.g^2*spread v x y := by
  apply mean.chord' v (Pattern.front_cont _ _) (Pattern.front_cont _ _) (Pattern.front_cont _ _)
  intro t ht
  let z (r : ℝ) := h.law.A r + 3*h.law.d*t
  have he {r} (hr : r ∈ Icc (-0.5:ℝ) 0) : z r ∈ Rebate.inputs := by
    have hf := m.left _ hr
    exact ⟨hf.1.1.trans (le_add_of_nonneg_right
      (mul_nonneg (by linarith [h.law.dpos]) ht.1)),
      le_trans (add_le_add le_rfl (mul_le_of_le_one_right (by linarith [h.law.dpos]) ht.2)) hf.2.2⟩
  have hu := h.smooth.interpolate hv (he hx) (he hy) (h.law.Φ x (z x)) (h.law.Φ y (z y))
  have hh : blend v (z x) (z y) = z (blend v x y) := by
    simp only [z,Law.mix_A,blend_add,blend_same]
  have hs : 0.26 * spread v (z x) (z y) = 0.26*h.law.g^2*spread v x y := by
    unfold z Law.A spread; ring
  change B.R.real.loss h.law B.T.spline B.p.c.real (z (blend v x y))
    (h.law.lost (z (blend v x y)) (h.law.Φ _ _)) ≤ _
  rw [← Law.mix_Φ,hh,hs] at hu
  exact hu

def coeff :=
  0.65*h.law.B^2 + 3*h.law.d*(0.26*h.law.g^2) +
    3*h.law.D*B.γ.real*((B.K.real+0.845)*h.law.B^2 + (B.L.real+0.845)*h.law.κ^2)

def err :=
  h.coeff/(4*B.T.spline.n^2) + 3*h.law.D*B.γ.real*
    (B.T.spline.tolerance B.K.real + B.G.spline.tolerance B.L.real)

lemma coeff_nonneg : 0 ≤ h.coeff := by
  have := h.law.dpos
  have := h.law.Dpos
  have := h.scale.1
  have := h.table.pos
  have := h.tests.pos
  unfold coeff
  positivity

lemma row_chord (m : h.law.Suitable) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-0.5:ℝ) 0) (hy : y ∈ Icc (-0.5:ℝ) 0) (hd : y-x = 1/B.T.spline.n) :
    blend v ((h.pattern e).rowPay x) ((h.pattern e).rowPay y) ≤
      (h.pattern e).rowPay (blend v x y) + h.err := by
  have ha := Spline.area_convex h.table.inc hv (h.law.A x) (h.law.A y)
  have hb := Spline.area_error h.table.lip (by norm_num) hv
    (h.law.b x-3*h.law.D) (h.law.b y-3*h.law.D)
  unfold defect at ha hb
  rw [blend_sub,blend_same,← Law.mix_b,show spread v (h.law.b x-3*h.law.D)
    (h.law.b y-3*h.law.D) = h.law.B^2*spread v x y by unfold Law.b spread; ring] at hb
  rw [← Law.mix_A] at ha
  have hc := mul_le_mul_of_nonneg_left (h.front_chord e m hv hx hy)
    (show 0 ≤ 3*h.law.d by linarith [h.law.dpos])
  have he := h.fee_chord e m hv hx.1 hy.1
  have hs := mul_le_mul_of_nonneg_left (spread_le v x y) h.coeff_nonneg
  rw [← neg_sub y x,hd,neg_sq,div_pow,one_pow,div_div,
    show (B.T.spline.n:ℝ)^2*4 = 4*B.T.spline.n^2 by ring, ← mul_div_assoc,mul_one] at hs
  simp only [Pattern.row_eq,blend_add,blend_sub,blend_mul]
  unfold feeError at he
  unfold err
  unfold coeff at hs ⊢
  rw [show (h.pattern e).f = B.T.spline from rfl]
  linarith only [ha,hb,hc,he,hs]

end Book.Sound
end Row
end
end Shannon
