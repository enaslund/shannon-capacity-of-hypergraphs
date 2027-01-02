module

public import Shannon.ProductMean

@[expose] public section

/-! # A checked lower estimate on a uniform subdivision -/

namespace Shannon
open Set MeasureTheory

namespace Exact

def total (p : ℕ → Exact) : ℕ → Exact
  | 0 => 0
  | n+1 => total p n + p n

lemma real_total (p : ℕ → Exact) (n) :
    (total p n).real = ∑ i ∈ Finset.range n, (p i).real := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,real_add,ih,Finset.sum_range_succ]

def fraction (i n : ℕ) := natural i/natural n

@[simp] lemma real_fraction (i n) : (fraction i n).real = (i:ℝ)/n := by simp [fraction]

lemma in_unit {i n : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (fraction i n).real ∈ Icc (0:ℝ) 1 := by
  rw [real_fraction]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

lemma sum_bound {f : ℝ → ℝ} (hf : Continuous f) {v : ℕ → Exact} {n : ℕ} (hn : 0 < n)
    (h : ∀ i < n, (v i).real ≤ mean (fun t => f (blend t (fraction i n).real
      (fraction (i+1) n).real))) :
    (total v n/natural n).real ≤ mean f := by
  let a (i : ℕ) := (fraction i n).real
  have h₀ : a 0 = 0 := by simp [a]
  have h₁ : a n = 1 := by simp [a,hn.ne']
  have he (i) : a (i+1)-a i = 1/(n:ℝ) := by simp only [a,real_fraction,Nat.cast_succ]; ring
  have hl : ∑ i ∈ Finset.range n, (v i).real/n ≤
      ∑ i ∈ Finset.range n, ∫ u in a i..a (i+1), f u := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← mean.change,he,one_div,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)) (by positivity)
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _),
    h₀,h₁] at hl
  rw [real_div,real_natural,real_total,Finset.sum_div]
  exact hl

end Exact

namespace Table
open Exact

structure Smooth (T : Table) (k : Exact) : Prop extends T.Valid where
  lip : T.spline.Steepness 1.3
  cur : T.spline.Curvature k.real
  pos : 0 ≤ k.real

variable (T : Table) (x y : Exact) {k : Exact}

def moment :=
  if Exact.le x y && Exact.le y x then T.atValue x/2
  else (T.firstAt y-T.meanArea x y)/(y-x)

variable {T} (h : T.Smooth k)
include h

lemma Smooth.moment (x y) : (T.moment x y).real = T.spline.moment x.real y.real := by
  simp only [Table.moment,Spline.moment,Bool.and_eq_true,Exact.le_iff,← le_antisymm_iff]
  split <;> simp [h.toValid.atValue,h.toValid.meanArea,h.toValid.firstAt]

end Table
end Shannon
