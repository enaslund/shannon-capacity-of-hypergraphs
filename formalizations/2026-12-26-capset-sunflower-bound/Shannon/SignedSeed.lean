module

public import Shannon.Residual
public import Shannon.AxialPrices

@[expose] public section

/-!
# Starting and closing a signed comparison

The signed input comes from the first prescribed rank or from the
49-word main arm of a seven-position product. In the latter case the
companion arm can enter the last binary extension. Three ordered positions price each of its
two large blocks. One additional position prices six of its words.
-/

namespace Shannon.Axial.Chains
open Tensor Target Tangent

structure Ticket where
  x : ℕ
  y : ℕ
  z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ

structure Attachment where
  shell : Ticket
  signed : Ticket
  low : ℕ
  mid : ℕ
  high : ℕ
  six : ℕ
  last : ℕ
  pair : ℕ
  split : ℕ
  root : ℕ
  input : ℕ
  line : ℕ

inductive Seed where
  | seven (i j k : ℕ) (left right : ℕ × ℕ) (extra : Option Attachment)
  | rank

namespace Seed
open Residual

variable (b : Book)

def center : Seed → Price
  | .seven i j k _ _ _ => N 5 * ratio b i + ratio b j + ratio b k
  | .rank => N 1

def arm (i j k : ℕ) (l : ℕ × ℕ) :=
  let a := ratio b i
  let t := ratio b j
  let s := ratio b k
  let g := N 5 * a^2
  let h := N 5 * a^3
  support b l.2 (h*t*s) (g*t + support b l.1 (a^5*s) (g*s+h))

def first : Seed → Price
  | .seven i j k l _ _ => arm b i j k l
  | .rank => N 2 + Price.direct (ref b) 0

def second : Seed → Price
  | .seven i j k _ l _ => arm b i k j l
  | .rank => N 2 + Price.direct (ref b) 0

def localCost (h : Bool) (l : Ticket) (c a m : Price) :=
  let x := ratio b l.x
  let y := ratio b l.y
  let z := ratio b l.z
  let u := if h then support b l.b (a*(y*z)+m*(x*(y*z))) (m*(y*z)+c*(x*(y*z)))
    else support b l.b (m*(x*(y*z))) (a*(y*z)+c*(x*(y*z)))
  let v := support b l.c (if h then support b l.a (a*(x*z)) (m*(x*z)) else a*(x*z))
    (m*z) + c*(y*z)
  let p := support b l.d (if h then support b l.a (a*(x*y)) (m*(x*y)) else a*(x*y)) (m*x)
  let q := (if h then support b l.e (a+m*y) m else support b l.e (m*y) a) + c*x
  support b l.g (support b l.f u v) (support b l.h p q + c*z) *
    (Y b l.x * (Y b l.y * Y b l.z))

def companion (i j k : ℕ) (l : Attachment) :=
  let a := ratio b i
  let t := ratio b j
  let s := ratio b k
  let u := t+s
  let v := t*s
  let y := a*u
  let m := N 2*a^4 + N 3*a^3*u + N 2*a^2*v
  let h := localCost b true l.shell (N 4*a^2+y) (a^5*v) m
  let g := localCost b false l.signed (N 3*a^2+y) (a^4+a^3*u+N 2*a^2*v) (N 2*a^3*u+a^2*v)
  let r := support b l.high (support b l.low (N 2*a^2*v) (a^3*t))
    (support b l.mid (a^3*s) (a*s+N 2*a^2)+a*t)
  let z := y+a^2
  let d := support b l.six (N 2*a*v + z*a) (z+v*a) * Y b i
  support b l.root h (support b l.split g (support b l.pair r (support b l.last d y)))

def close (s : Seed) (p : Price) : Price :=
  match s with
  | .rank => p * Price.inverse (ref b) 4
  | .seven i j k _ _ extra =>
    let value := match extra with
      | none => p
      | some l => Grid.extend grid b l.input l.line (N 1) (companion b i j k l) p
    value * (Y b i ^ 5 * Y b j * Y b k)

noncomputable section
variable (M : Market)

private lemma five : M.Valid b (N 5) 5 := by simpa using M.num b (by decide : 0 < 5)

private lemma arm_ok (i j k : ℕ) (l : ℕ × ℕ) :
    M.Valid b (arm b i j k l) (side M.V (M.t i).v (M.t j).v (M.t k).v) := by
  have a := M.vratio b i
  have t := M.vratio b j
  have s := M.vratio b k
  have g := (five b M).mul (a.pow 2)
  have h := (five b M).mul (a.pow 3)
  exact ((h.mul t).mul s).support
    ((g.mul t).add (((a.pow 5).mul s).support ((g.mul s).add h) l.1)) l.2

private lemma local_ok {c a m : Price} {r u w : ℝ} (h : Bool) (l : Ticket)
    (hc : M.Valid b c r) (ha : M.Valid b a u) (hm : M.Valid b m w) :
    M.Valid b (localCost b h l c a m)
      (if h then Schedule.shellCost M.V r u w else A M.V r u w) := by
  have x := M.vratio b l.x
  have y := M.vratio b l.y
  have z := M.vratio b l.z
  have t := (M.y b l.x).mul ((M.y b l.y).mul (M.y b l.z))
  have cancel {v d : ℝ} (e : v ≤ d *
      (Binary.s M.V (M.t l.x).v * (Binary.s M.V (M.t l.y).v * Binary.s M.V (M.t l.z).v))) :
      v * ((M.t l.x).y * ((M.t l.y).y * (M.t l.z).y)) ≤ d := by
    have p := mul_le_mul_of_nonneg_right e t.pos.le
    rw [Contact.bill,Contact.bill,Contact.bill] at p
    have hx := (M.t l.x).yp
    have hy := (M.t l.y).yp
    have hz := (M.t l.z).yp
    exact p.trans_eq (by field_simp)
  have yz := y.mul z
  have xyz := x.mul yz
  have xz := x.mul z
  have xy := x.mul y
  cases h
  · have p := (hm.mul xyz).support ((ha.mul yz).add (hc.mul xyz)) l.b
    have q := ((ha.mul xz).support (hm.mul z) l.c).add (hc.mul yz)
    have g := (ha.mul xy).support (hm.mul x) l.d
    have k := ((hm.mul y).support ha l.e).add (hc.mul x)
    exact (((p.support q l.f).support ((g.support k l.h).add (hc.mul z)) l.g).mul t).mono
      (cancel (ThreeBits.three_bound M.V hc.pos ha.pos hm.pos x.pos y.pos z.pos))
  · have p := ((ha.mul yz).add (hm.mul xyz)).support ((hm.mul yz).add (hc.mul xyz)) l.b
    have q := (((ha.mul xz).support (hm.mul xz) l.a).support (hm.mul z) l.c).add (hc.mul yz)
    have g := ((ha.mul xy).support (hm.mul xy) l.a).support (hm.mul x) l.d
    have k := ((ha.add (hm.mul y)).support hm l.e).add (hc.mul x)
    exact (((p.support q l.f).support ((g.support k l.h).add (hc.mul z)) l.g).mul t).mono
      (cancel (ThreeBits.four_bound M.V hc.pos ha.pos hm.pos x.pos y.pos z.pos))

private lemma companion_ok (i j k : ℕ) (l : Attachment) :
    M.Valid b (companion b i j k l) (spare M.V (M.t i).v (M.t j).v (M.t k).v) := by
  have a := M.vratio b i
  have t := M.vratio b j
  have s := M.vratio b k
  have two := M.two b
  have three : M.Valid b (N 3) 3 := by simpa using M.num b (by decide : 0 < 3)
  have four : M.Valid b (N 4) 4 := by simpa using M.num b (by decide : 0 < 4)
  have u := t.add s
  have v := t.mul s
  have y := a.mul u
  have b2 := two.mul (a.pow 2)
  have m := ((two.mul (a.pow 4)).add ((three.mul (a.pow 3)).mul u)).add (b2.mul v)
  have h := local_ok b M true l.shell (((four.mul (a.pow 2)).add y)) ((a.pow 5).mul v) m
  have g := local_ok b M false l.signed ((three.mul (a.pow 2)).add y)
    (((a.pow 4).add ((a.pow 3).mul u)).add (b2.mul v))
    (((two.mul (a.pow 3)).mul u).add ((a.pow 2).mul v))
  have r := ((b2.mul v).support ((a.pow 3).mul t) l.low).support
    ((((a.pow 3).mul s).support ((a.mul s).add b2) l.mid).add (a.mul t)) l.high
  have z := y.add (a.pow 2)
  have p := (two.mul a).mul v
  have d := (((p.add (z.mul a)).support (z.add (v.mul a)) l.six).mono
    (segment_bound M.V p.pos v.pos z.pos a.pos)).mul (M.y b i)
  rw [Contact.bill,one_div,mul_assoc,inv_mul_cancel₀ (M.t i).yp.ne',mul_one] at d
  exact h.support (g.support (r.support (d.support y l.last) l.pair) l.split) l.root

theorem valid (s : Seed) :
    ∃ z u w, M.Valid b (center b s) z ∧ M.Valid b (first b s) u ∧ M.Valid b (second b s) w ∧
      ∀ p, M.Valid b p (A M.V z u w) → M.Valid b (close b s p) 1 := by
  cases s with
  | rank =>
    have a := (M.two b).add (M.pointCost b)
    have v : M.Valid b (Price.inverse (ref b) 4) (gateValue M.V M.q)⁻¹ := M.inverse b 4
    refine ⟨_,_,_,M.one b,a,a,fun p hp => (hp.mul v).mono ?_⟩
    exact le_of_eq (mul_inv_cancel₀ (M.firstGate b).pos.ne')
  | seven i j k l r e =>
    have a := M.vratio b i
    have t := M.vratio b j
    have s := M.vratio b k
    have z := (((five b M).mul a).add t).add s
    refine ⟨_,_,_,z,arm_ok b M i j k l,arm_ok b M i k j r,?_⟩
    intro p hp
    have h := Residual.bound M.V a.pos t.pos s.pos
    have d := (((M.y b i).pow 5).mul (M.y b j)).mul (M.y b k)
    have cost := mul_le_mul_of_nonneg_right h d.pos.le
    have eq : _ ≤ (1:ℝ) := cost.trans (by
      simp only [Contact.bill]
      have hi := (M.t i).yp
      have hj := (M.t j).yp
      have hk := (M.t k).yp
      exact le_of_eq (by field_simp))
    cases e with
    | none =>
      have lower := signed.lower M.V
        ![1,spare M.V (M.t i).v (M.t j).v (M.t k).v,main M.V (M.t i).v (M.t j).v (M.t k).v] 2
      exact ((hp.mono lower).mul d).mono eq
    | some l =>
      exact (((M.one b).extend (companion_ok b M i j k l) hp l.input l.line).mul d).mono eq

end
end Seed
end Shannon.Axial.Chains
