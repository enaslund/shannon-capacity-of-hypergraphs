module

public import Shannon.TableMeans

@[expose] public section

namespace Shannon.Row.Formula
open Exact

variable (R : Formula) (p : Params) (T : Table) (x y a b : Exact)

def raw :=
  (R.primitive x (p.M x)-R.primitive x (p.M x-p.slope*a))/p.slope

def single :=
  let atU := fun u => R.raw p (mix u x y) (mix u a b)
  (7*atU 0+32*atU (1/4)+12*atU (1/2)+32*atU (3/4)+7*atU 1)/90

def two :=
  let u := R.limit p x
  let v := R.limit p y
  let w := Exact.switch a b u v
  let z := mix w x y
  let r := min (mix w a b) (mix w u v)
  if Exact.le 1 w && Exact.le w 1 then R.single p x y (min a u) (min b v)
  else w*R.single p x z (min a u) r+(1-w)*R.single p z y r (min b v)

def total :=
  (T.meanArea (p.A x+a) (p.A y+b)-T.meanArea (p.A x) (p.A y) -
    R.two p x y a b)/p.c

def debit :=
  let w := Exact.switch a b 0 0
  let z := mix w x y
  let r := max (mix w a b) 0
  if Exact.le 1 w && Exact.le w 1 then R.total p T x y (max a 0) (max b 0)
  else w*R.total p T x z (max a 0) r+(1-w)*R.total p T z y r (max b 0)

def payment := R.debit p T x y (p.L x-a) (p.L y-b)

variable {p T} (h : p.Proper) (ht : T.Valid)

lemma real_raw : (R.raw p x a).real = R.real.raw h.law x.real a.real := by
  simp [raw,Rebate.raw,Params.Proper.law,Law.slope,Law.M,Law.L,Law.b,Law.A,Law.β,Law.Φ,Law.C]

lemma real_single : (R.single p x y a b).real =
    R.real.singleCredit h.law x.real y.real a.real b.real := by
  simp [single,Rebate.singleCredit,Deg.boole,R.real_raw _ _ h]

lemma real_two : (R.two p x y a b).real =
    R.real.twoCredits h.law x.real y.real a.real b.real := by
  simp only [two,Bool.and_eq_true,Exact.le_iff,← le_antisymm_iff,Exact.real_switch,
    Exact.real_lit,R.real_limit _ h]
  split
  · rename_i hh
    simp [Rebate.twoCredits,Rebate.limit,← hh,R.real_limit _ h,R.real_single _ _ _ _ h]
  simp only [Rebate.twoCredits,Rebate.limit,Exact.real_add,Exact.real_mul,Exact.real_sub,
    Exact.real_min,Exact.real_switch,Exact.real_mix,Exact.real_lit,R.real_limit _ h,
    R.real_single _ _ _ _ h]
  norm_num

include ht

lemma real_total : (R.total p T x y a b).real =
    R.real.total h.law T.spline p.c.real x.real y.real a.real b.real := by
  simp only [total,Rebate.total,Exact.real_div,Exact.real_sub,Exact.real_add,
    R.real_two _ _ _ _ h,ht.meanArea]
  simp [Law.A,Params.Proper.law]

lemma real_debit : (R.debit p T x y a b).real =
    R.real.debit h.law T.spline p.c.real x.real y.real a.real b.real := by
  simp only [debit,Bool.and_eq_true,Exact.le_iff,← le_antisymm_iff,Exact.real_switch,
    Exact.real_lit]
  split
  · rename_i hh
    norm_num at hh
    simp [Rebate.debit,← hh,R.real_total _ _ _ _ h ht]
  simp [Rebate.debit,R.real_total _ _ _ _ h ht]

theorem real_payment : (R.payment p T x y a b).real =
    R.real.debit h.law T.spline p.c.real x.real y.real
      (h.law.L x.real-a.real) (h.law.L y.real-b.real) := by
  rw [payment,R.real_debit _ _ _ _ h ht]
  simp [Law.L,Law.A,Law.b,Law.β,Params.Proper.law]

end Shannon.Row.Formula
