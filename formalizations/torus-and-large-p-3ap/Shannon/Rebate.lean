module

public import Shannon.Pattern

@[expose] public section

/-!
# Bounding the loss on deleting an initial segment

The charge for unused width in the *next* row is subtracted in
computing what we lose in this row. We minorize this charge by a
quartic, stopping where the unused width becomes small.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Law intervalIntegral

namespace Law
variable (p : Law)

/-- Unused width at the first possible letter of the bottom strip. -/
def M (x : ℝ) := p.L (p.A x)-p.Φ x (p.A x)
def slope := p.K-(p.B+p.g)

@[fun_prop] lemma continuous_M : Continuous p.M := by unfold M Φ; fun_prop

lemma unused (x u : ℝ) :
    p.L (p.A x+u)-p.Φ x (p.A x+u) = p.M x-p.slope*u := by
  unfold M slope L b A Φ; ring

end Law

structure Rebate where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  r : ℝ
  start : ℝ
  rate : ℝ

namespace Rebate

variable (R : Rebate) (p : Law) (F : Spline) (c x z l : ℝ)

def A := R.a+R.e*(x+1/4)
def B := R.b+R.f*(x+1/4)
def C := R.c+R.g*(x+1/4)

def poly := -R.r+z*(R.A x+z*(R.B x+z*(R.C x+z*R.d)))

def primitive :=
  z*(-R.r+z*(R.A x/2+z*(R.B x/3+z*(R.C x/4+z*(R.d/5)))))

/-- Width left at the stopping point. -/
def finish := R.start+R.rate*x

def stop := max 0 ((p.M x-R.finish x)/p.slope)
def bill := R.poly x (p.M x-p.slope*l)

def credit :=
  (R.primitive x (p.M x)-R.primitive x (p.M x-p.slope*min l (R.stop p x)))/p.slope

def area := F.integral 1 (p.A x+l)-F.integral 1 (p.A x)
def loss := (area p F x l - R.credit p x l)/c

lemma derive : HasDerivAt (R.primitive x) (R.poly x z) z := by
  have h := hasDerivAt_id' z
  have h₁ := (h.mul_const (R.d/5)).const_add (R.C x/4)
  have h₂ := (h.mul h₁).const_add (R.B x/3)
  have h₃ := (h.mul h₂).const_add (R.A x/2)
  have h₄ := (h.mul h₃).const_add (-R.r)
  exact (h.mul h₄).congr_deriv (by simp only [Pi.mul_apply,poly]; ring)

@[fun_prop] lemma cont_bill : Continuous (R.bill p x) := by unfold bill poly; fun_prop

@[fun_prop] lemma cont_loss : Continuous (Function.uncurry (R.loss p F c)) := by
  change Continuous (fun v : ℝ × ℝ => R.loss p F c v.1 v.2)
  unfold loss area credit stop finish primitive A B C
  fun_prop

lemma int_bill (hs : 0 < p.slope) :
    (∫ u in 0..min l (R.stop p x), R.bill p x u) = R.credit p x l := by
  let g (u : ℝ) := p.M x-p.slope*u
  have hg (u) : HasDerivAt g (-p.slope) u :=
    by simpa only [g,mul_one] using ((hasDerivAt_id' u).const_mul p.slope).const_sub (p.M x)
  have he := Shape.primitive (f := R.poly x) (F := R.primitive x)
    (neg_ne_zero.mpr hs.ne') (by unfold poly; fun_prop) (R.derive x) hg
    0 (min l (R.stop p x))
  simpa only [bill,credit,g,mul_zero,sub_zero,div_neg,← neg_div,neg_sub] using he

lemma area_eq :
    area p F x l = ∫ r in p.A x..p.A x+l, F.val r := by
  exact (integral_eq_sub_of_hasDerivAt (f := F.integral 1) (f' := F.val)
    (fun r _ => F.derive 0 r) (F.continuous.intervalIntegrable _ _)).symm

lemma cost (hc : 0 < c) (hs : 0 < p.slope) :
    c*R.loss p F c x l =
      (∫ r in p.A x..p.A x+l, F.val r) -
      ∫ u in 0..min l (R.stop p x), R.bill p x u := by
  rw [loss,mul_div_cancel₀ _ hc.ne',area_eq,int_bill _ _ _ _ hs]

structure Valid : Prop where
  cp : 0 < c
  tilt : 0 < p.slope
  range : ∀ x, p.short x → R.stop p x ∈ Icc 0 (3*p.d)
  small : ∀ x, p.short x → ∀ u ∈ Ioo 0 (R.stop p x), R.bill p x u ≤ F.val (p.A x+u)
  claim : ∀ x, p.short x → ∀ u ∈ Ioo 0 (R.stop p x),
    R.bill p x u ≤ R.loss p F c (p.A x+u) (p.lost (p.A x+u) (p.Φ x (p.A x+u)))

end Rebate
end
end Shannon.Row
