module

public import Shannon.Approx

@[expose] public section

/-!
# Integer evaluation of the two sums in a payoff

We round once for the base on each axis and once for each fourth
or sixth power of a menu amplitude. The product and the product
times the sum of normalizers have scales S¹² and S¹³. We compute
both sums with unsigned integers. At the extra sample, adding
instead of subtracting gives an upper bound for their magnitudes.
-/

namespace Shannon.TernaryCorner
open Finset Quad Table
noncomputable section

def Rep (f : FieldFn) (v : Sample → ℕ) (n : ℕ) :=
  Approx f (fun p => v (some p) / (scale : ℝ)^n) (v none / (scale : ℝ)^n) n

namespace Rep
variable {f g : FieldFn} {u v : Sample → ℕ} {n m : ℕ}

theorem one (h : Sampled f u) : Rep f u 1 := by simpa only [Rep,Sampled,pow_one] using h

theorem mul (h : Rep f u n) (k : Rep g v m) :
    Rep (fun p => f p * g p) (fun p => u p * v p) (n+m) := by
  simpa only [Rep,Nat.cast_mul,pow_add,div_mul_div_comm] using Approx.mul h k

variable {I : Type} [Fintype I] {F : I → FieldFn} {V : I → Sample → ℕ}

theorem sum (h : ∀ i, Rep (F i) (V i) n) :
    Rep (fun p => ∑ i, F i p) (fun p => ∑ i, V i p) n := by
  simpa only [Rep,Nat.cast_sum,div_eq_mul_inv,← sum_mul] using Approx.sum h

theorem prod (h : ∀ i, Rep (F i) (V i) n) :
    Rep (fun p => ∏ i, F i p) (fun p => ∏ i, V i p) (Fintype.card I*n) := by
  simpa only [Rep,Nat.cast_prod,prod_div_distrib,prod_const,card_univ,← pow_mul,
    Nat.mul_comm n] using Approx.prod h

theorem le (h : Rep f u n) (p : Pair) : u (some p) ≤ u none := by
  have e := (le_abs_self _).trans (Approx.bound h p)
  exact_mod_cast (div_le_div_iff_of_pos_right (pow_pos scale_pos n)).mp e

end Rep

structure Factors (α : Type) where
  B : J → ℕ → α
  C : ℕ → α
  Z : ℕ → α

namespace Factors
variable {α : Type} [CommSemiring α]

def first (l : Factors α) (d : Table) :=
  ∑ i : Fin d.rows, factor l.B l.C (d.entry i.val)
def second (l : Factors α) (d : Table) :=
  ∑ i : Fin d.rows, factor l.B l.C (d.entry i.val) * charge l.Z (d.entry i.val)

def den := 3*scale^13
def top (x y : ℕ) := 21*scale*x + 2*y
def num (x y : ℕ) : ℤ := 21*(scale : ℤ)*x - 2*y
def eval (x y : ℕ) : ℝ := num x y / (den : ℝ)
def Small (d : Table) (l : Factors ℕ) := top (l.first d) (l.second d) ≤ 300 * den

structure Good (L : Point → Factors ℝ) (l : Sample → Factors ℕ) : Prop where
  base : ∀ j r, Sampled (fun p => (L p).B j r) (fun p => (l p).B j r)
  amp : ∀ i, Sampled (fun p => (L p).C i) (fun p => (l p).C i)
  normal : ∀ i, Sampled (fun p => (L p).Z i) (fun p => (l p).Z i)

namespace Good
variable {L : Point → Factors ℝ} {l : Sample → Factors ℕ}

theorem line (h : Good L l) (e : Entry) :
    Rep (fun p => factor (L p).B (L p).C e) (fun p => factor (l p).B (l p).C e) 12 :=
  by
    have a := (Rep.prod (fun j : J => Rep.one (h.base j (input e j.val)))).mul
      (Rep.prod fun t : J => Rep.prod fun j : J => Rep.one (h.amp (pick e t.val j.val)))
    simp only [Fintype.card_fin] at a
    exact a

theorem main (h : Good L l) (d : Table) :
    Rep (fun p => (L p).first d) (fun p => (l p).first d) 12 :=
  Rep.sum fun i : Fin d.rows => h.line (d.entry i.val)

theorem amount (h : Good L l) (e : Entry) :
    Rep (fun p => charge (L p).Z e) (fun p => charge (l p).Z e) 1 := by
  have a := Rep.sum fun t : J => Rep.sum fun j : J => Rep.one (h.normal (pick e t.val j.val))
  exact a

theorem penalty (h : Good L l) (d : Table) :
    Rep (fun p => (L p).second d) (fun p => (l p).second d) 13 :=
  by
    have a := Rep.sum fun i : Fin d.rows => (h.line (d.entry i.val)).mul (h.amount (d.entry i.val))
    exact a

private theorem at_node (x y : ℕ) :
    (21*(x/(scale:ℝ)^12) - 2*(y/(scale:ℝ)^13))/3 = eval x y := by
  simp only [eval,num,den,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have := scale_pos
  field_simp

theorem approx (h : Good L l) (d : Table) (k : Small d (l none)) :
    Approx (fun p => d.score (L p).B (L p).C (L p).Z)
      (fun p => eval ((l (some p)).first d) ((l (some p)).second d)) 300 13 := by
  have a := (Approx.const 21 (by norm_num)).mul (h.main d)
  have b := (Approx.const 2 (by norm_num)).mul (h.penalty d)
  have t := ((a.mono le_rfl (show 0+12 ≤ 0+13 by decide)).sub b).div
    (by norm_num : (0:ℝ) ≤ 3)
  simp only [at_node] at t
  refine t.mono ?_ le_rfl
  have e : 21*(scale:ℝ)*(l none).first d + 2*(l none).second d ≤
      300*(3*(scale:ℝ)^13) := by exact_mod_cast k
  have := scale_pos
  field_simp
  linarith

end Good

/-- An array of intervals of amplitudes determines the normalizers. -/
def make (d : Table) (B : J → ℕ → ℕ) (C A : ℕ → ℕ) : Factors ℕ where
  B := B
  C := C
  Z i := ∑ a : Fin (count (d.rangeOf i)), A (start (d.rangeOf i)+a.val)

def real {b : ℕ} (d : Table) (F : Point → Fin b → Law) (U : ℕ → FieldFn)
    (p : Point) : Factors ℝ where
  B := base (F p)
  C i := U i p ^ 4
  Z := d.normal (fun i => U i p)

theorem make_good {b : ℕ} (d : Table) {F : Point → Fin b → Law} {U : ℕ → FieldFn}
    {B : Sample → J → ℕ → ℕ} {C A : Sample → ℕ → ℕ}
    (hb : ∀ j r, Sampled (fun p => base (F p) j r) (fun p => B p j r))
    (hc : ∀ i, Sampled (fun p => U i p ^ 4) (fun p => C p i))
    (ha : ∀ i, Sampled (fun p => U i p ^ 6) (fun p => A p i)) :
    Good (real d F U) (fun p => make d (B p) (C p) (A p)) := by
  refine ⟨hb,hc,fun i => ?_⟩
  have t := Rep.sum fun a : Fin (count (d.rangeOf i)) =>
    Rep.one (ha (start (d.rangeOf i)+a.val))
  simp only [Rep,pow_one] at t
  exact t

end Factors

end
end Shannon.TernaryCorner
