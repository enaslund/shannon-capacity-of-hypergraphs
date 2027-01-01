module

public import Shannon.Payout

@[expose] public section

/-!
# Error propagation at the quadrature nodes

A single majorant controls the polynomial, the approximate values
and the absolute error. This makes error counts additive under
multiplication even in the presence of small or vanishing factors.
-/

namespace Shannon.TernaryCorner
open Finset Quad
noncomputable section

def δ : ℝ := 1/2^56
theorem delta_pos : 0 < δ := by norm_num [δ]

structure Approx (f : FieldFn) (v : Pair → ℝ) (a : ℝ) (n : ℕ) : Prop where
  major : Major f a
  bound : ∀ p, |v p| ≤ a
  error : ∀ p, |f (loc p) - v p| ≤ n * δ * a

namespace Approx
variable {f g : FieldFn} {u v : Pair → ℝ} {a b : ℝ} {n m : ℕ}

theorem here (h : Major f a) (p : Pair) : |f (loc p)| ≤ a :=
  h.point _ (coord_unit _) (coord_unit _)

theorem of_major (h : Major f a) : Approx f (fun p => f (loc p)) a 0 :=
  ⟨h, here h, by simp⟩

theorem const (c : ℝ) (hc : 0 ≤ c) : Approx (fun _ => c) (fun _ => c) c 0 :=
  of_major ((Major.const c).mono (abs_of_nonneg hc).le)

theorem mono (h : Approx f u a n) (e : a ≤ b) (d : n ≤ m) : Approx f u b m := by
  refine ⟨h.major.mono e,fun p => (h.bound p).trans e,fun p => (h.error p).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast d) delta_pos.le)
    e h.major.nn (mul_nonneg (by positivity) delta_pos.le)

theorem add (h : Approx f u a n) (k : Approx g v b n) :
    Approx (fun p => f p + g p) (fun p => u p + v p) (a+b) n := by
  refine ⟨h.major.add k.major,fun p => (abs_add_le _ _).trans
    (add_le_add (h.bound p) (k.bound p)),fun p => ?_⟩
  rw [add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h.error p) (k.error p))

theorem sub (h : Approx f u a n) (k : Approx g v b n) :
    Approx (fun p => f p - g p) (fun p => u p - v p) (a+b) n := by
  refine ⟨h.major.sub k.major,fun p => (abs_sub _ _).trans
    (add_le_add (h.bound p) (k.bound p)),fun p => ?_⟩
  rw [sub_sub_sub_comm,mul_add]
  exact (abs_sub _ _).trans (add_le_add (h.error p) (k.error p))

theorem mul (h : Approx f u a n) (k : Approx g v b m) :
    Approx (fun p => f p * g p) (fun p => u p * v p) (a*b) (n+m) := by
  refine ⟨h.major.mul k.major,fun p => ?_,fun p => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (h.bound p) (k.bound p) (abs_nonneg _) h.major.nn
  · rw [show f (loc p)*g (loc p) - u p*v p =
      (f (loc p)-u p)*v p + f (loc p)*(g (loc p)-v p) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul (h.error p) (k.bound p) (abs_nonneg _)
      ((abs_nonneg _).trans (h.error p)))
      (mul_le_mul (here h.major p) (k.error p) (abs_nonneg _) h.major.nn)).trans
    push_cast
    exact le_of_eq (by ring)

theorem div (h : Approx f u a n) {c : ℝ} (p : 0 ≤ c) :
    Approx (fun x => f x/c) (fun x => u x/c) (a/c) n := by
  simp only [div_eq_mul_inv]
  exact h.mul (const _ (inv_nonneg.mpr p))

variable {I : Type} {F : I → FieldFn} {V : I → Pair → ℝ} {A : I → ℝ}

theorem sum [Fintype I] (h : ∀ i, Approx (F i) (V i) (A i) n) :
    Approx (fun p => ∑ i, F i p) (fun p => ∑ i, V i p) (∑ i, A i) n := by
  refine ⟨Major.sum _ fun i _ => (h i).major,fun p =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h i).bound p),fun p => ?_⟩
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h i).error p)

theorem prod [Fintype I] (h : ∀ i, Approx (F i) (V i) (A i) n) :
    Approx (fun p => ∏ i, F i p) (fun p => ∏ i, V i p) (∏ i, A i) (Fintype.card I * n) := by
  classical
  rw [← card_univ]
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using const 1 zero_le_one
  | insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (_ * n)]
    exact (h i).mul ih

theorem average (h : Approx f u a n) :
    (∑ p, weight p * u p) - 2*(n*δ*a) ≤ plane f := by
  have hp := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) delta_pos.le) h.major.nn
  change _ ≤ ∑ p, weight p * f (loc p)
  rw [sub_le_comm,← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_right weight_sum hp)
  rw [sum_mul]
  exact sum_le_sum fun p _ => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h.error p)).1]) (weight_nn p)

end Approx

/-- The extra sample `none` stores the bound at radius 3/2. -/
abbrev Sample := Option Pair

/-- One unit of downward rounding at a node, or upward rounding
with a small floor in the bound. All the inputs here are nonnegative. -/
def rounded (num den : ℕ) (p : Sample) :=
  Nat.add (Nat.div (Nat.mul num scale) den) (match p with | some _ => 0 | none => 72057594037927936)

def Sampled (f : FieldFn) (v : Sample → ℕ) :=
  Approx f (fun p => v (some p) / (scale : ℝ)) (v none / (scale : ℝ)) 1

theorem sampled {f : FieldFn} (num den : Sample → ℕ) (pos : ∀ p, 0 < den p)
    (rep : ∀ p, f (loc p) = num (some p) / (den (some p) : ℝ))
    (ma : Major f (num none / (den none : ℝ))) :
    Sampled f (fun p => rounded (num p) (den p) p) := by
  have s := scale_pos
  let z (p : Sample) := ((num p * scale / den p : ℕ) : ℝ)
  have le (p : Sample) : z p / scale ≤ num p / (den p : ℝ) := by
    have d : (0:ℝ) < den p := by exact_mod_cast pos p
    rw [div_le_div_iff₀ s d]
    unfold z
    exact_mod_cast Nat.div_mul_le_self _ _
  have lt (p : Sample) : num p / (den p : ℝ) < (z p + 1)/scale := by
    have d : (0:ℝ) < den p := by exact_mod_cast pos p
    rw [div_lt_div_iff₀ d s]
    unfold z
    exact_mod_cast (Nat.div_lt_iff_lt_mul (pos p)).mp (Nat.lt_succ_self _)
  have u : num none / (den none : ℝ) ≤ (z none + 72057594037927936)/scale :=
    (lt none).le.trans (div_le_div_of_nonneg_right (by norm_num) s.le)
  simp only [Sampled,rounded,Nat.add_eq,Nat.mul_eq,Nat.add_zero,Nat.cast_add,
    Nat.cast_ofNat]
  refine ⟨ma.mono u,fun p => ?_,fun p => ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact (le _).trans (by rw [← rep]; exact (le_abs_self _).trans (Approx.here (ma.mono u) p))
  · change |f (loc p) - z (some p)/scale| ≤ (1:ℕ) * δ * ((z none + 72057594037927936)/scale)
    rw [rep,abs_of_nonneg (sub_nonneg.mpr (le _))]
    apply (sub_le_iff_le_add'.mpr _)
    apply (lt _).le.trans
    rw [← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ s.le
    have b : 0 ≤ z none := by unfold z; positivity
    norm_num [δ]
    linarith

end
end Shannon.TernaryCorner
