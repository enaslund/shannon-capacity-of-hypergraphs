module

public import Shannon.Bonus

@[expose] public section

/-! # Prices on undivided portions of an interval -/

namespace Shannon.Row
open Set Rebate

structure Portion where
  l : Edge
  r : Edge
  cut : Bool
  w : Face

namespace Portion
variable (P : Portion) (B : Book)

def x := P.l.tile P.r

def check :=
  P.l.le P.r && (Face.const (-1/2)).lt P.x &&
    (!P.cut || P.x.le (Face.const (-1/20)))

def full : Curve :=
  ⟨P.r.map B.T.firstAt - P.l.map B.T.firstAt,65/100*P.r.diff^2⟩

def charges : Edge :=
  ⟨B.R.payment B.p B.T P.l.l P.r.l P.w.a P.w.b,
    B.R.payment B.p B.T P.l.r P.r.r P.w.c P.w.d⟩

def deduct : Curve :=
  if P.cut then ⟨-P.charges B,26/100*P.l.diff.squareMean P.r.diff⟩ else 0

def plain : Revenue :=
  ⟨B.p.t • (P.full B+(P.deduct B).byLength (P.r-P.l)),allowance P.l P.r⟩

noncomputable section
open MeasureTheory

variable {B} (h : B.Sound) (v u : ℝ)

def tax :=
  if P.cut then B.R.real.loss h.law B.T.spline B.p.c.real
    (P.x.eval v u) (h.law.lost (P.x.eval v u) (P.w.eval v u)) else 0

@[fun_prop] lemma cont_tax : Continuous (P.tax h v) := by
  unfold tax Law.lost
  split <;> fun_prop

variable {P v u}

lemma ordered (b : P.check) (hv : v ∈ Icc (0:ℝ) 1) : P.l.eval v ≤ P.r.eval v := by
  simp only [check,Bool.and_eq_true] at b
  exact Edge.mono hv b.1.1

lemma lower (b : P.check) (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    -0.5 < P.x.eval v u := by
  simp only [check,Bool.and_eq_true] at b
  have he := Face.strict hv hu b.1.2
  rw [Face.eval_const] at he; norm_num at he ⊢; exact he

lemma range (b : P.check) (c : P.cut) (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    P.x.eval v u ∈ inputs := by
  refine ⟨(lower b hv hu).le,?_⟩
  simp only [check,c,Bool.not_true,Bool.false_or,Bool.and_eq_true] at b
  have he := Face.mono hv hu b.2
  rw [Face.eval_const] at he; norm_num at he ⊢; exact he

include h
lemma area (P : Portion) (hv : v ∈ Icc (0:ℝ) 1) :
    (P.full B).eval v ≤ ∫ x in P.l.eval v..P.r.eval v, B.T.spline.val x := by
  have hl := Spline.area_convex h.table.inc hv P.l.l.real P.l.r.real
  have hr := Spline.area_error h.table.lip (by norm_num) hv P.r.l.real P.r.r.real
  rw [Spline.area,full,Curve.eval,Edge.eval_sub]
  simp only [Edge.eval,Edge.map,h.table.toValid.firstAt,
    Exact.real_mul,Exact.real_div,Exact.real_pow,Edge.real_diff,Exact.real_lit,weight]
  unfold defect spread at *
  norm_num at *
  linarith only [hl,hr]

lemma average_tax (b : P.check) (c : P.cut) :
    (P.charges B).l.real = mean (P.tax h 0) ∧
    (P.charges B).r.real = mean (P.tax h 1) := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have ho : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have ha := range b c hz hz
  have hb := range b c hz ho
  have hc := range b c ho hz
  have hd := range b c ho ho
  simp only [x,Edge.eval_tile,blend_zero,blend_one,Edge.eval_zero,Edge.eval_one] at ha hb hc hd
  change _ = mean (fun t => P.tax h 0 t) ∧ _ = mean (fun t => P.tax h 1 t)
  simp only [charges,Formula.real_payment _ _ _ _ _ h.params h.table.toValid,
    tax,c,ite_true,x,Face.eval,Edge.tile,blend_zero,blend_one]
  exact ⟨(h.smooth.toSmooth.integral_eq _ _ ha hb _ _).symm,
    (h.smooth.toSmooth.integral_eq _ _ hc hd _ _).symm⟩

lemma tax_chord (b : P.check) (c : P.cut) (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    P.tax h v u ≤ blend v (P.tax h 0 u) (P.tax h 1 u) +
      0.26*spread v (P.x.eval 0 u) (P.x.eval 1 u) := by
  have he := h.smooth.interpolate hv (range (v:=0) b c (by simp) hu) (range (v:=1) b c (by simp) hu)
    (P.w.eval 0 u) (P.w.eval 1 u)
  rw [← Face.between,← Face.between] at he
  simp only [tax,c,ite_true]; exact he

lemma discount (b : P.check) (hv : v ∈ Icc (0:ℝ) 1) :
    (P.deduct B).eval v ≤ -mean (P.tax h v) := by
  by_cases c : P.cut = true
  swap
  · change _ ≤ -mean (fun t => P.tax h v t)
    simp [deduct,c,tax]
  have he := mean.mono (P.cont_tax h v) (by unfold spread; fun_prop)
    (fun u hu => tax_chord h b c hv hu)
  have hs : (fun u => 0.26*spread v (P.x.eval 0 u) (P.x.eval 1 u)) =
      fun u => 0.26*weight v*(blend u P.l.diff.real P.r.diff.real)^2 := by
    ext u
    simp only [x,Edge.eval_tile,Edge.eval_zero,Edge.eval_one,Edge.real_diff,spread,weight,blend]
    ring
  rw [mean.add (blend_cont continuous_const (P.cont_tax h 0) (P.cont_tax h 1))
    (by unfold spread; fun_prop),hs,mean.mix v (P.cont_tax h 0) (P.cont_tax h 1),mean.mul,
    Face.squareMean,← (average_tax h b c).1,← (average_tax h b c).2] at he
  rw [deduct,ite_eq_left c,Curve.eval,Edge.eval_neg]
  simp only [Edge.eval,Exact.real_mul,
    Exact.real_div,Exact.real_lit]
  norm_num at he ⊢
  linarith only [he]

end
end Portion
end Shannon.Row
