module

public import Shannon.Panel
public import Shannon.TablePatch

@[expose] public section

/-! # The prices used by each ticket -/

namespace Shannon.Row
open Set

structure Instrument where
  T : Table
  k : Exact
  scale : Exact

namespace Instrument
variable (I J : Instrument) (x x' y y' : Face)

def simple := I.scale • I.T.singlePatch I.k x x'
def product (n : ℕ) := (I.scale*J.scale) • I.T.pairPatch J.T I.k J.k x x' y y' n

noncomputable section

def val (r) := I.scale.real*I.T.spline.val r

structure Good : Prop where
  check : I.T.Smooth I.k
  top : I.T.spline.v I.T.spline.n ≤ 1
  pos : 0 ≤ I.scale.real

@[fun_prop] lemma continuous : Continuous I.val := continuous_const.mul I.T.spline.continuous

namespace Good
variable {I J x x' y y'} {v u : ℝ} (i : I.Good) (j : J.Good)
include i

lemma nonneg (r) : 0 ≤ I.val r := mul_nonneg i.pos (i.check.toValid.nonneg _)

lemma simple (hx : (Face.const (-1/2)).lt x) (hx' : (Face.const (-1/2)).lt x')
    (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (I.simple x x').eval v u ≤ mean (fun t => I.val (x.point x' v u t)) := by
  simp only [Instrument.simple,Patch.eval_smul,val,mean.mul]
  exact mul_le_mul_of_nonneg_left (i.check.single_patch hx hx' hv hu) i.pos

include j
lemma product {n} (hn : 0 < n)
    (hx : (Face.const (-1/2)).lt x) (hx' : (Face.const (-1/2)).lt x')
    (hy : (Face.const (-1/2)).lt y) (hy' : (Face.const (-1/2)).lt y')
    (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (I.product J x x' y y' n).eval v u ≤
    mean (fun t => J.val (y.point y' v u t) * I.val (x.point x' v u t)) := by
  rw [Instrument.product,Patch.eval_smul,Exact.real_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (i.check.pair_patch j.check i.top j.top hn hx hx' hy hy' hv hu)
    (mul_nonneg i.pos j.pos)) (le_of_eq ?_)
  rw [← mean.mul]
  exact mean.congr fun t _ => by unfold val; ring

end Good
end
end Instrument

structure Register extends Book where
  J : Instrument

namespace Register
variable (A : Register)

def first : Instrument := ⟨A.T,A.K,A.p.t⟩
def second : Instrument := ⟨A.G,A.L,A.γ⟩

structure Sound : Prop extends A.toBook.Sound where
  joint : A.J.Good

namespace Sound
variable {A} (h : A.Sound)

include h in
lemma first : A.first.Good :=
  ⟨h.table,h.top.le,h.params.tp.1.le⟩

include h in
lemma second : A.second.Good :=
  ⟨h.tests,h.max,h.scale.1.le⟩

noncomputable def rates : Rates :=
  ⟨A.first.val,A.second.val,A.J.val,h.first.nonneg,h.second.nonneg,h.joint.nonneg,
    Instrument.continuous _,Instrument.continuous _,Instrument.continuous _⟩

end Sound
end Register

namespace Panel
open Face
variable (W : Panel) (A : Register)

def mult : Exact := if W.K.twin then 2 else 1

def estimate (n : ℕ) : Patch :=
  if W.K.route = .free then
    if W.K.test = .free then .flat (const W.mult)
    else if W.K.test = .plus ∧ W.K.twin then A.J.simple W.y W.y'
    else W.mult • A.second.simple W.y W.y'
  else if W.K.test = .free then W.mult • A.first.simple W.x W.x'
  else if W.K.test = .plus ∧ W.K.twin then A.first.product A.J W.x W.x' W.y W.y' n
  else W.mult • A.first.product A.second W.x W.x' W.y W.y' n

def inRange :=
  (const (-1/2)).lt W.x && (const (-1/2)).lt W.x' &&
    (const (-1/2)).lt W.y && (const (-1/2)).lt W.y'

noncomputable section
variable {A W} (h : A.Sound) {v u : ℝ}
lemma mult_pos (W : Panel) : 0 ≤ W.mult.real := by unfold mult; split <;> simp

lemma mult_real (W : Panel) :
    W.mult.real = if W.K.twin then 2 else 1 := by simp [mult,apply_ite Exact.real]

theorem eval_estimate {n} (hn : 0 < n) (hr : W.inRange)
    (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (W.estimate A n).eval v u ≤ W.K.expected h.rates (W.x.eval v u) (W.x'.eval v u)
      (W.y.eval v u) (W.y'.eval v u) := by
  simp only [inRange,Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hx,hx'⟩,hy⟩,hy'⟩ := hr
  have hq : ∀ x, W.K.route.value h.rates x =
      if W.K.route = .free then 1 else A.first.val x := by
    intro x; cases e : W.K.route <;> rfl
  have hp : ∀ y, W.K.test.value h.rates W.K.twin y =
      if W.K.test = .plus ∧ W.K.twin then A.J.val y
      else W.mult.real*(if W.K.test = .free then 1 else A.second.val y) := by
    intro y; rw [mult_real]; rfl
  simp only [Ticket.expected,Ticket.price,hq,hp,estimate]
  by_cases ht : W.K.test = .free
  · by_cases hm : W.K.route = .free
    · simp [hm,ht]
    simp only [hm,ht,ite_false,ite_true,reduceCtorEq,false_and,Patch.eval_smul,
      mul_one,mean.mul]
    exact mul_le_mul_of_nonneg_left (h.first.simple hx hx' hv hu) W.mult_pos
  by_cases hp : W.K.test = .plus ∧ W.K.twin
  · by_cases hm : W.K.route = .free
    · simp only [hp,hm,ite_true,mul_one]
      exact h.joint.simple hy hy' hv hu
    simp only [hp,hm,ite_false]
    exact h.first.product h.joint hn hx hx' hy hy' hv hu
  by_cases hm : W.K.route = .free
  · simp only [hp,hm,ht,ite_true,ite_false,mul_one,Patch.eval_smul,mean.mul]
    exact mul_le_mul_of_nonneg_left (h.second.simple hy hy' hv hu) W.mult_pos
  simp only [hp,hm,ht,ite_false,Patch.eval_smul,mul_assoc,mean.mul]
  exact mul_le_mul_of_nonneg_left (h.first.product h.second hn hx hx' hy hy' hv hu) W.mult_pos

end
end Panel
end Shannon.Row
