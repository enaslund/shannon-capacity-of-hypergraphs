module

public import Shannon.Pooled.Polynomial
public import Shannon.Definitions

@[expose] public section

/-! # Certifying the price of an entire interval of widths -/

namespace Shannon.Probe.Pooled
noncomputable section

def curve (e : ℚ) : ℚ :=
  91/1000*e + 16/1000*max (e-44/1000) 0 + 8/1000*max (e-93/1000) 0 +
  8/1000*max (e-112/1000) 0 + 11/1000*max (e-137/1000) 0 +
  56/1000*max (e-151/1000) 0 + 9/1000*max (e-172/1000) 0

lemma curve_cast (a : ℚ) : (curve a:ℝ) = pooledGain a := by
  norm_num [curve,pooledGain]

lemma chord {a b : ℚ} {z e : ℝ} (hz : 0 ≤ z) (he : (a:ℝ)+z*b = (1+z)*e) :
    (1+z)*pooledGain e ≤ (curve a:ℝ) + z*curve b := by
  have h (t : ℝ) : (1+z)*max (e-t) 0 ≤ max (a-t) 0 + z*max (b-t) 0 := by
    rw [mul_max_of_nonneg _ _ (by linarith : 0 ≤ 1+z),mul_zero]
    refine max_le ?_ (by positivity)
    linarith only [he,le_max_left ((a:ℝ)-t) 0,
      mul_le_mul_of_nonneg_left (le_max_left ((b:ℝ)-t) 0) hz]
  rw [curve_cast,curve_cast]
  unfold pooledGain
  linarith only [he,h 0.044,h 0.093,h 0.112,h 0.137,h 0.151,h 0.172]

structure Segment where
  a : ℚ
  b : ℚ
  h : ℚ
  w : ℚ
  k : ℕ

namespace Segment
open Poly

variable (S : Segment)

def power := powers (1+curve S.a) (1+curve S.b)
def edge := times S.a S.b
def gain := times (curve S.a) (curve S.b)
def d (x : ℚ) (i : Bool) := 1-S.w*x-if i then x else 0
def side (i : Bool) := times (S.d S.a i) (S.d S.b i)
def l := S.h*(1-1/S.w)
def basic (n : ℕ) (x : ℚ) := x^(n+1) / ((n+1).factorial:ℚ)

def shift (i : Bool) (F : ℕ → ℚ → Poly) (n : ℕ) (x : ℚ) :=
  let p := F (n+1)
  let q := p (x-S.h)
  add (S.side i (F n x)) (S.edge (scale (S.w/S.h)
    (add (Poly.sub (p x) q) (if i then Poly.sub (p (x-S.l)) q else []))))

def count (i : Bool) : ℕ → ℕ → ℚ → Poly
  | 0,n,x => if 0 < x then [basic n x] else []
  | k+1,n,x =>
      if 0 < x then
        add (if i then scale (basic n x) (S.gain (S.power k)) else [])
          (S.shift i (count i k) n x)
      else []

def gap :=
  Poly.sub (S.edge (Poly.sub (S.count false S.k 0 2) (S.count true S.k 0 1)))
    (add (S.edge (S.power S.k)) (S.gain (S.power S.k)))

def check : Bool :=
  decide (0 < S.a ∧ S.b ≤ 2/5 ∧ 0 < S.h ∧ 1 ≤ S.w ∧ (1+S.w)*S.b ≤ 1) && Poly.pos S.gap

lemma basic_val {x : ℚ} (hx : 0 < x) (i n) :
    (basic n x : ℝ) = initial i (n+1) x := by
  have h : 0 < (x:ℝ) := by exact_mod_cast hx
  cases i <;> simp [basic,initial,h,h.le]

end Segment
end
end Shannon.Probe.Pooled
