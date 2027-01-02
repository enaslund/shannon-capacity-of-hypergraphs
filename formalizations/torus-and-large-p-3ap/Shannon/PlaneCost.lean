module

public import Shannon.Moments

@[expose] public section

namespace Shannon.Row.Plane
open Set Finset

/-- The rate to be ruled out, in the two regimes. -/
noncomputable def target (p : Bool) : ℝ := if p then 0.584400 else 0.583100
noncomputable def factor (p : Bool) : ℝ := 1.094*(2*target p)^2
noncomputable def bonus (p : Bool) : ℝ := if p then 0.1276 else 0

lemma factor_gt (p) : 1.48 < factor p := by cases p <;> norm_num [factor,target]

namespace Ledger

def plus (T : Ledger) (x : ℕ) :=
  500000 * T.quad x 0 + 204500 * T.quad x 1194000000 + 1000000 * T.quad x 2094000000

def minus (T : Ledger) (p : Bool) (x : ℕ) :=
  454500 * T.quad x 1000000000 +
  6404000000000 * T.linear x 1194000000 + 90000000000000 * T.linear x 1205417000 +
  (if p then 186200 else 250000) * T.quad x 1351500000 +
  (if p then 127600 else 0) * T.quad x 1445500000 +
  (if p then 436200 else 500000) * T.quad x 1539500000 +
  500000 * T.quad x 1648500000

def extra (p b : Bool) : ℕ :=
  if b then (if p then 1338695629100000000000000000000000 else 1337568155500000000000000000000000)
  else 0

def unit (p : Bool) : ℕ := if p then 1494506223360000000000000 else 1487864549360000000000000

def deduction (b : Bool) (l : ℕ) :=
  (if b then 1000000000000000 else 500000000000000) * (l*l)

def accept (T : Ledger) (p b : Bool) (x l z : ℕ) : Bool :=
  decide (T.minus p x + deduction b l + unit p*z ≤ T.plus x + extra p b)

def give (T : Ledger) (p b : Bool) (x l : ℕ) : ℕ :=
  (T.plus x + extra p b - (T.minus p x + deduction b l)) / unit p

noncomputable section
variable {T : Ledger} {x k l z : ℕ} {p b : Bool}

lemma mean_add (T : Ledger) (x) (f g : ℝ → ℝ) :
    T.mean x (fun t => f t+g t) = T.mean x f + T.mean x g := by
  simp only [mean,mul_add,sum_add_distrib]

lemma mean_sub (T : Ledger) (x) (f g : ℝ → ℝ) :
    T.mean x (fun t => f t-g t) = T.mean x f - T.mean x g := by
  simp only [mean,mul_sub,sum_sub_distrib]

lemma mean_mul (T : Ledger) (x) (a : ℝ) (f : ℝ → ℝ) :
    T.mean x (fun t => a*f t) = a*T.mean x f := by
  simp only [mean,mul_left_comm a,Finset.mul_sum]

lemma to_point (T : Ledger) (x : ℕ) (a : ℝ) (k : ℕ) (ha : a = point k) (h : T.Valid) :
    T.mean x (square a) = T.quad x k / (1000000000000000000000000000:ℝ) :=
  ha.symm ▸ (h.eval x k).2

set_option maxHeartbeats 800000 in
lemma Valid.absolute (h : T.Valid) (p x) :
    T.mean x (curve (bonus p)) =
    ((T.plus x : ℝ)-T.minus p x)/1000000000000000000000000000000000 := by
  unfold curve
  simp only [mean_add,mean_sub,mean_mul]
  rw [to_point _ _ _ 0 (by norm_num [point]) h,to_point _ _ _ 1000000000
    (by norm_num [point]) h,to_point _ _ _ 1194000000 (by norm_num [point]) h,
    to_point _ _ _ 1351500000 (by norm_num [point]) h,
    to_point _ _ _ 1445500000 (by norm_num [point]) h,
    to_point _ _ _ 1539500000 (by norm_num [point]) h,
    to_point _ _ _ 1648500000 (by norm_num [point]) h,
    to_point _ _ _ 2094000000 (by norm_num [point]) h,
    show (1.194:ℝ) = point 1194000000 by norm_num [point],(h.eval _ 1194000000).1,
    show (1.205417:ℝ) = point 1205417000 by norm_num [point],(h.eval _ 1205417000).1]
  cases p <;> simp only [plus,minus,bonus,Bool.false_eq_true,ite_false,ite_true] <;>
    push_cast <;> ring

lemma extra_eq (p b) :
    ((extra p b:ℕ):ℝ) = 1000000000000000000000000000000000 * overlap b * curve (bonus p) 2.094 := by
  cases p <;> cases b <;> norm_num [extra,overlap,curve,bonus,square,hinge]

lemma deduction_eq (b l) :
    (deduction b l:ℝ) = 1000000000000000000000000000000000 *
      ((1+overlap b)*(point l)^2/2) := by
  cases b <;> simp [deduction,point,overlap] <;> ring

lemma unit_eq (p) : (unit p:ℝ) = 1000000000000000000000000*factor p := by
  cases p <;> norm_num [unit,factor,target]

lemma Valid.paid (h : T.Valid) (he : T.accept p b x l z = true) :
    factor p*point z ≤ T.mean x (curve (bonus p)) +
      overlap b*curve (bonus p) 2.094 - (1+overlap b)*(point l)^2/2 := by
  rw [h.absolute]
  have hu : ((T.minus p x + deduction b l + unit p*z : ℕ):ℝ) ≤
      ((T.plus x + extra p b:ℕ):ℝ) := Nat.cast_le.mpr (of_decide_eq_true he)
  push_cast at hu
  rw [deduction_eq,unit_eq,extra_eq] at hu
  unfold point at *
  linarith only [hu]

end
end Ledger
end Shannon.Row.Plane
