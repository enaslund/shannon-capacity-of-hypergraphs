module

public import Shannon.Parts

@[expose] public section

/-! # Summing the three ranges of a row -/

namespace Shannon.Row
open Set Alphabet Shannon.Tree

namespace Part
variable (A : Register) (R : Ramp) (up : Bool) (l r : Edge)

def place (r : Edge) : Edge → List Part → Bool
  | b, [] => b.le r
  | b, K::t => b.le K.P.l && K.check A R up && place r K.P.r t

def sum : List Part → Revenue
  | [] => 0
  | K::t => K.revenue A R up + sum t

variable {A R up l r} [regime : Policy]

lemma collect (D : Stage A) {v} (hv : v ∈ Icc (0:ℝ) 1) (d : (R.atRow v).Fits D.law)
    {cs : List Part} (p : place A R up r l cs) :
    D.a*(sum A R up cs).eval v D.s ≤
      (onSide (D.stream d R.m.real) up).pay (l.eval v) (r.eval v) := by
  induction cs generalizing l with
  | nil =>
    rw [sum,Revenue.eval_zero,mul_zero]
    exact Stream.nonneg _ (Edge.mono hv p)
  | cons K cs ih =>
    simp only [place,Bool.and_eq_true] at p
    rw [sum,Revenue.eval_add,mul_add]
    refine (add_le_add (bound D hv d p.1.2) (ih p.2)).trans ?_
    rw [Stream.add]
    exact Stream.subpay _ (Edge.mono hv p.1.1) le_rfl

end Part

structure Margin where
  low : List Part
  high : List Part

namespace Margin
variable (M : Margin) (A : Register) (R : Ramp) (T : Revenue)

def revenue :=
  Part.sum A R false M.low + ((1/(2*A.p.c):Exact) • T) +
    ((1/2:Exact) • Part.sum A R true M.high)

def place :=
  Part.place A R false R.lo R.a M.low &&
  Part.place A R true (reflect R.hi) (reflect R.endp) M.high

def increase (x : Exact) :=
  if Exact.le x (-611/10000) then (287/10000 : Exact)
  else if Exact.le x (22/100) then 214/10000 else 0

def verify (grow : Bool) :=
  let P := M.revenue A R T
  M.place A R && A.compare R.x P.base &&
    (!grow || Exact.le (A.p.c*increase R.x.bottom) P.extra)

noncomputable section
variable [regime : Policy] {M A R T} {v : ℝ} {grow : Bool}

omit regime in
lemma real_increase (x : Exact) : (increase x).real = bonus.fn x.real := by
  unfold increase
  simp only [bonus,initialPart,Exact.le_iff]
  split_ifs <;> norm_num at * <;> linarith

lemma paid (D : Stage A) (hv : v ∈ Icc (0:ℝ) 1) (d : (R.atRow v).Fits D.law)
    (h : M.place A R)
    (hm : D.a/(2*A.p.c.real)*T.eval v D.s ≤
      (D.stream d R.m.real).pay (R.lo.eval v) (R.hi.eval v)) :
    D.a*(M.revenue A R T).eval v D.s ≤ A.p.c.real*quote D.V (D.F (R.x.eval v)) := by
  simp only [place,Bool.and_eq_true] at h
  have hl := Part.collect D hv d h.1
  have hr := Part.collect D hv d h.2
  simp only [Part.onSide,ite_true,Bool.false_eq_true,ite_false,eval_reflect,
    Stream.mirror_pay] at hl hr
  let G := D.stream d R.m.real
  have he := add_le_add hl hm
  rw [Stream.add] at he
  have hu : D.a*(Part.sum A R true M.high).eval v D.s/2 ≤ G.pay (R.hi.eval v) (R.endp.eval v) :=
    (div_le_iff₀' (by norm_num)).mpr hr
  have hk := add_le_add he hu
  rw [Stream.add,Ramp.endp,Edge.eval_add] at hk
  refine le_trans ?_ (hk.trans (D.upper d R.m.real))
  norm_num only [revenue,Revenue.eval_add,Revenue.eval_smul,Exact.real_div,Exact.real_lit,
    Exact.real_mul,Nat.cast_one,Nat.cast_ofNat]
  exact le_of_eq (by ring)

lemma bound (D : Stage A) (hv : v ∈ Icc (0:ℝ) 1) (d : (R.atRow v).Fits D.law)
    (h : M.verify A R T grow) (hs : grow = false → D.s = 1)
    (hm : D.a/(2*A.p.c.real)*T.eval v D.s ≤
      (D.stream d R.m.real).pay (R.lo.eval v) (R.hi.eval v)) :
    D.a*(D.bid.request (R.x.eval v)+D.bid.ε) ≤ quote D.V (D.F (R.x.eval v)) := by
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Exact.le_iff,
    Exact.real_mul,real_increase] at h
  apply le_of_mul_le_mul_left _ D.cp
  refine le_trans ?_ (paid D hv d h.1.1 hm)
  let P := M.revenue A R T
  have he : (D.s-1)*(A.p.c.real*bonus.fn (R.x.eval v)) ≤ (D.s-1)*P.extra.real := by
    rcases h.2 with a|a
    · simp [hs a]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (bonus_anti (Edge.lower _ hv)) D.cp.le).trans a) (sub_nonneg.mpr D.hs.1)
  have hk := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (D.ok.toSound.compare h.1.2 hv)
      (zero_le_one.trans D.hs.1)) he) D.ha.1.le
  simp only [Bid.request,Stage.bid,Stage.pattern,Pattern.bid,Book.Sound.pattern,Revenue.eval,P] at hk ⊢
  linarith only [hk,mul_nonneg
    (mul_nonneg (mul_nonneg D.ha.1.le (sub_nonneg.mpr D.hs.1)) D.cp.le)
    (mul_nonneg D.ok.params.tp.1.le D.ok.pos.le)]

end
end Margin
end Shannon.Row
