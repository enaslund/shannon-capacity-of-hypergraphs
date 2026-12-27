module

public import Shannon.Residual
public import Shannon.AxialPrices

@[expose] public section

/-!
# Starting and closing a signed comparison

The signed input comes from the first prescribed rank or from the
49-word main arm of a seven-position product. In the latter case the
companion arm can enter the last binary extension. Its inner signed
gate uses the common coefficient for the center at equal arm weights.
-/

namespace Shannon.Axial.Chains
open Tensor Target Tangent

structure Attachment where
  left : ℕ
  low : ℕ
  mid : ℕ
  high : ℕ
  split : ℕ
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

def companion (i j k : ℕ) (l : Attachment) :=
  let a := ratio b i
  let u := ratio b j + ratio b k
  let v := ratio b j * ratio b k
  let y := a*u
  let m := N 2 * a^4 + N 3 * a^3 * u + N 2 * a^2 * v
  let z := N 2 * a^2 + y
  let left := Price.direct (ref b) 1 * (N 4 * a^2 + y) +
    (support b l.left (a^5 * v) m + m) * Price.fixed 1 2
  let low := support b l.low (N 2 * a^3 * u + N 4 * a * v) (N 2 * z)
  support b l.split left (support b l.high (support b l.mid low z) y)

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

private lemma average {a t s : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) :
    rate M.V * a + (t+s)*(1/2) ≤ A M.V a t s := by
  have e := A_mix M.V a t s s t (1/2) (1/2) ha.le ht.le hs.le hs.le ht.le
    (by norm_num) (by norm_num) (by norm_num)
  rw [A_swap M.V a s t,show 1/2*t+1/2*s=(t+s)/2 by ring,
    show 1/2*s+1/2*t=(t+s)/2 by ring] at e
  linarith only [e,rate_line M.V ha (show 0 < (t+s)/2 by positivity)]

private lemma companion_ok (i j k : ℕ) (l : Attachment) :
    M.Valid b (companion b i j k l) (spare M.V (M.t i).v (M.t j).v (M.t k).v) := by
  have a := M.vratio b i
  have t := M.vratio b j
  have s := M.vratio b k
  have two := M.two b
  have three : M.Valid b (N 3) 3 := by simpa using M.num b (by decide : 0 < 3)
  have four : M.Valid b (N 4) 4 := by simpa using M.num b (by decide : 0 < 4)
  have half : M.Valid b (Price.fixed 1 2) (1/2) := by
    simpa using M.fixed b (by decide : 0 < 1) (by decide : 0 < 2)
  have u := t.add s
  have v := t.mul s
  have y := a.mul u
  have m := ((two.mul (a.pow 4)).add ((three.mul (a.pow 3)).mul u)).add
    ((two.mul (a.pow 2)).mul v)
  have z := (two.mul (a.pow 2)).add y
  have h := (four.mul (a.pow 2)).add y
  have r := ((a.pow 5).mul v).support m l.left
  have left := (((M.coeff b).mul h).add ((r.add m).mul half)).mono (average M h.pos r.pos m.pos)
  have low := (((two.mul (a.pow 3)).mul u).add ((four.mul a).mul v)).support (two.mul z) l.low
  exact left.support ((low.support z l.mid).support y l.high) l.split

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
