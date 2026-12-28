module

public import Shannon.AdmJointEvolution
public import Shannon.AdmDiscount
public import Shannon.AdmRates
public import Shannon.AdmFiber

@[expose] public section

/-!
# A signed support from a joint evolution

Either block may be fixed at unit cost. Evaluating a truncated series on
the symbolic prices keeps a lower bound by omitting all terms of degree
above one in the free prices.
-/

namespace Shannon.Adm.Partition.JointData
open Tensor Linear Finset AdmEvolution.Driver

def inputs (b c e : DirectionPair) (k : Tr Term) (H : Four Term) (B C P O : Tr Term) :
    JointData Term := ⟨b.left,b.right,c.alpha,c.beta,e.alpha,e.beta,k,H,B,C,P,O⟩

def lift (d : JointData Term) : JointData Linear :=
  ⟨scalar d.u,scalar d.v,scalar d.α,scalar d.β,scalar d.η,scalar d.θ,fixed d.k,
    ⟨scalar d.H.a,scalar d.H.b,scalar d.H.c,scalar d.H.d⟩,fixed d.B,fixed d.C,fixed d.P,fixed d.O⟩

def stages (d : JointData Linear) (t : Bool) (tick : ℕ) (x y : Tr Linear) :
    ℕ → Four Linear × Four Linear
  | 0 => let p := d.seed x y; (p,p)
  | j+1 =>
    let (r,q) := d.stages t tick x y j
    let r' := d.speed t y r
    let u := frac (tick^(j+1)) (grid^(j+1) * (j+1).factorial)
    (r',advance q (scalar u) r')

def value (d : JointData Term) (t : Bool) (tick n : ℕ) (x y : Tr Linear) :=
  Linear.scale (discount tick) (d.lift.finish y (d.lift.stages t tick x y n).2)

def evolve (t side : Bool) (tick n : ℕ) (p : Tr Term)
    (b c e : DirectionPair) (k : Tr Term) (H : Four Term) (B C P O : Tr Term) :=
  let d := inputs b c e k H B C P O
  if side then head (d.value t tick n (fixed p) (head basic)).l
  else head (d.value t tick n (head basic) (fixed p)).l

structure Follows (z : ℕ → ℝ) (d : JointData Term) (D : JointData ℝ) : Prop where
  u : OK z d.u D.u
  v : OK z d.v D.v
  a : OK z d.α D.α
  b : OK z d.β D.β
  e : OK z d.η D.η
  h : OK z d.θ D.θ
  k : Tracks z d.k D.k
  H : Trace4 z d.H D.H
  B : Tracks z d.B D.B
  C : Tracks z d.C D.C
  P : Tracks z d.P D.P
  O : Tracks z d.O D.O

variable {V : Global adm} {z : ℕ → ℝ} {d : JointData Term} {D : JointData ℝ}
  {x y : Tr Linear} {X Y : Four ℝ → Tr ℝ}
  {w : Four Linear} {W : Four ℝ → Four ℝ}

lemma three_ok (hz : Box z) {p : Tr Term} {P : Tr ℝ} (h : Tracks z p P)
    {a b c : Linear} {A B C : Value} (ha : Represents z a A)
    (hb : Represents z b B) (hc : Represents z c C) :
    Represents z (three (fixed p) a b c) (fun i => three P (A i) (B i) (C i)) :=
  (((Represents.scalar h.1).times hz ha).plus hz
    ((Represents.scalar h.2.1).times hz hb)).plus hz ((Represents.scalar h.2.2).times hz hc)

lemma odd_ok (hz : Box z) {p : Tr Term} {P : Tr ℝ} (h : Tracks z p P)
    (hx : Models3 z x X) (hy : Models3 z y Y) :
    Represents z (odd (fixed p) x y) (fun i => odd P (X i) (Y i)) :=
  three_ok hz h ((hx.1.times hz hy.2.2).plus hz (hx.2.2.times hz hy.1))
    (hx.2.1.times hz hy.2.2) (hx.2.2.times hz hy.2.1)

lemma Follows.seed (hd : Follows z d D) (hz : Box z)
    (hx : Models3 z x X) (hy : Models3 z y Y) :
    Models4 z (d.lift.seed x y) (fun i => D.seed (X i) (Y i)) := by
  refine ⟨hx.1,hx.2.1,hx.2.2,?_⟩
  have a := (Represents.scalar hd.H.1).times hz (hx.2.1.times hz hy.1)
  have b := (Represents.scalar hd.H.2.1).times hz (hx.1.times hz hy.2.1)
  have c := (Represents.scalar hd.H.2.2.1).times hz (hx.2.1.times hz hy.2.1)
  have e := (Represents.scalar hd.H.2.2.2).times hz (hx.2.2.times hz hy.2.2)
  exact ((a.plus hz b).plus hz c).plus hz e

lemma Follows.speed (hd : Follows z d D) (hz : Box z) (t : Bool)
    (hy : Models3 z y Y) (hw : Models4 z w W) :
    Models4 z (d.lift.speed t y w) (fun i => D.speed t (Y i) (W i)) := by
  obtain ⟨a,b,c,q⟩ := hw
  have u := Represents.scalar hd.u
  have v := Represents.scalar hd.v
  have α := Represents.scalar hd.a
  have β := Represents.scalar hd.b
  have η := Represents.scalar hd.e
  have θ := Represents.scalar hd.h
  have ad := (a.times hz hy.1).times hz u
  cases t
  · have odd := odd_ok hz hd.B (x := head w) (X := fun i => head (W i)) ⟨a,b,c⟩ hy
    exact ⟨Represents.zero,three_ok hz hd.k (a.times hz u) (b.times hz u) (c.times hz v),
      ((a.times hz v).plus hz (α.times hz (c.times hz u))).plus hz (β.times hz (b.times hz v)),
      three_ok hz hd.k ad (q.times hz u) (odd.times hz v)⟩
  · have l := three_ok hz hd.B (c.times hz hy.1) (c.times hz hy.2.1) (b.times hz hy.2.2)
    have r := three_ok hz hd.C ((a.times hz hy.2.2).plus hz (b.times hz hy.1))
      (b.times hz hy.2.1) (c.times hz hy.2.2)
    exact ⟨Represents.zero,
      ((a.times hz u).plus hz (α.times hz (b.times hz v))).plus hz (β.times hz (c.times hz u)),
      three_ok hz hd.k (a.times hz v) (c.times hz v) (b.times hz u),
      (ad.plus hz (η.times hz (l.times hz u))).plus hz (θ.times hz (r.times hz v))⟩

lemma Follows.finish (hd : Follows z d D) (hz : Box z)
    (hy : Models3 z y Y) (hw : Models4 z w W) :
    Represents z (d.lift.finish y w) (fun i => D.finish (Y i) (W i)) :=
  three_ok hz hd.O (hw.1.times hz hy.1) hw.2.2.2 (odd_ok hz hd.P hw.head hy)

lemma advance_ok (hz : Box z)
    {v : Four Linear} {Q : Four ℝ → Four ℝ} {a : Term} {b : ℝ}
    (hv : Models4 z v Q) (ha : OK z a b) (hw : Models4 z w W) :
    Models4 z (advance v (scalar a) w) (fun i => advance (Q i) b (W i)) := by
  have h := Represents.scalar ha
  exact ⟨hv.1.plus hz (h.times hz hw.1),hv.2.1.plus hz (h.times hz hw.2.1),
    hv.2.2.1.plus hz (h.times hz hw.2.2.1),hv.2.2.2.plus hz (h.times hz hw.2.2.2)⟩

lemma Follows.stages (hd : Follows z d D) (hz : Box z) (t : Bool) (tick : ℕ)
    (hx : Models3 z x X) (hy : Models3 z y Y) (n : ℕ) :
    Models4 z (d.lift.stages t tick x y n).1
      (fun i => (D.speed t (Y i))^[n] (D.seed (X i) (Y i))) ∧
    ∃ Q, Models4 z (d.lift.stages t tick x y n).2 Q ∧
      ∀ i, D.finish (Y i) (Q i) =
        series (D.payoff t (Y i) (D.seed (X i) (Y i))) ((tick:ℝ)/grid) n := by
  induction n with
  | zero =>
    exact ⟨hd.seed hz hx hy,_,hd.seed hz hx hy,by simp [payoff,series]⟩
  | succ n ih =>
    obtain ⟨hw,Q,hQ,eq⟩ := ih
    have hs := hd.speed hz t hy hw
    have ht := frac_ok (y := z) (m := tick^(n+1))
      (mul_pos (pow_pos gp (n+1)) (Nat.factorial_pos (n+1)))
    simp only [JointData.stages,Function.iterate_succ_apply']
    refine ⟨hs,_,advance_ok hz hQ ht hs,fun i => ?_⟩
    rw [finish_advance,eq,series,series,sum_range_succ _ (n+1)]
    simp only [payoff,Function.iterate_succ_apply',Nat.cast_pow,Nat.cast_mul,div_pow]
    ring

lemma Follows.value (hd : Follows z d D) (hz : Box z) (t : Bool) (tick n : ℕ)
    (hx : Models3 z x X) (hy : Models3 z y Y) :
    Represents z (d.value t tick n x y)
      (fun i => Real.exp (-((tick:ℝ)/grid)) *
        series (D.payoff t (Y i) (D.seed (X i) (Y i))) ((tick:ℝ)/grid) n) := by
  obtain ⟨_,Q,hQ,eq⟩ := hd.stages hz t tick hx hy n
  simp_rw [← eq]
  exact (hd.finish hz hy hQ).scale (discount_ok tick)

lemma inputs_ok {b c e : DirectionPair} {k : Tr Term} {H : Four Term} {B C P O : Tr Term}
    (hb : Certified V z b) (hc : Certified V z c) (he : Certified V z e) (hk : Edge V z k)
    (hh : Major V z H) (hB : Supports V z B) (hC : Supports V z C) (hP : Supports V z P)
    (hO : Supports V z O) : ∃ D, Follows z (inputs b c e k H B C P O) D ∧ Valid V D := by
  obtain ⟨u,v,_,_,hu,hv,_,_,ctrl,_⟩ := hb
  obtain ⟨_,_,α,β,_,_,ha,hb,_,left⟩ := hc
  obtain ⟨_,_,η,θ,_,_,hn,ht,_,right⟩ := he
  obtain ⟨r,hr,edge⟩ := hk
  obtain ⟨q,hq,minor⟩ := hh
  obtain ⟨X,hx,lB⟩ := hB
  obtain ⟨Y,hy,lC⟩ := hC
  obtain ⟨Z,hz,lP⟩ := hP
  obtain ⟨W,hw,lO⟩ := hO
  exact ⟨⟨u,v,α,β,η,θ,r,q,X,Y,Z,W⟩,⟨hu,hv,ha,hb,hn,ht,hr,hq,hx,hy,hz,hw⟩,
    ⟨hu.1,hv.1,ha.1,hb.1,hn.1,ht.1,nn₃ hr,hq.nn,nn₃ hx,nn₃ hy,nn₃ hz,nn₃ hw,
      ctrl,left,right,edge,minor,lB,lC,lP,lO⟩⟩

theorem evolve_ok (hz : Box z) (t side : Bool) (tick n : ℕ)
    {p : Tr Term} {b c e : DirectionPair} {k : Tr Term} {H : Four Term} {B C P O : Tr Term}
    (hp : Duo V z p) (hb : Certified V z b) (hc : Certified V z c) (he : Certified V z e)
    (hk : Edge V z k) (hh : Major V z H) (hB : Supports V z B) (hC : Supports V z C)
    (hP : Supports V z P) (hO : Supports V z O) :
    Supports V z (evolve t side tick n p b c e k H B C P O) := by
  obtain ⟨D,hD,g⟩ := inputs_ok hb hc he hk hh hB hC hP hO
  obtain ⟨w,hw,hu⟩ := hp
  have h := (whole Target.signed V hu.1 hu.2).1
  have ht : 0 ≤ (tick:ℝ)/grid := by positivity
  cases side
  · apply (hD.value hz t tick n basis_ok.head (fixed_ok hw)).supports
    intro a b c ha hb hc
    have hy : N3 ⟨a,b,c⟩ := ⟨ha.le,hb.le,hc.le⟩
    have e := g.discount_series t hy (nn₃ hw)
      (ground_cost V Target.signed hy.vec ⟨0,ha⟩) h ht n
    rw [mul_one] at e
    exact e
  · apply (hD.value hz t tick n (fixed_ok hw) basis_ok.head).supports
    intro a b c ha hb hc
    have hy : N3 ⟨a,b,c⟩ := ⟨ha.le,hb.le,hc.le⟩
    have e := g.discount_series t (nn₃ hw) hy h
      (ground_cost V Target.signed hy.vec ⟨0,ha⟩) ht n
    rw [one_mul] at e
    exact e

end Shannon.Adm.Partition.JointData
