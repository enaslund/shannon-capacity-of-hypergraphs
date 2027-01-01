module

public import Shannon.Generic

@[expose] public section

/-!
# Symmetric natural density

Floor the cumulative sum of weights in [0,1]. The integer first
differences give a subset of the support, with discrepancy less
than one on every interval.
-/

namespace Shannon
noncomputable section
open Finset Filter Topology
open scoped Classical

def HasDensity (A : Set ℤ) (b : ℝ) : Prop :=
  Tendsto (fun m : ℕ =>
    (((Icc (-(m:ℤ)) m).filter (· ∈ A)).card : ℝ) / (2*m+1)) atTop (𝓝 b)

namespace Density

def avg (a : ℤ → ℝ) (m : ℕ) := (∑ j ∈ Icc (-(m:ℤ)) m, a j) / (2*m+1)

lemma count (m : ℕ) : ((Icc (-(m:ℤ)) m).card : ℝ) = 2*(m:ℝ)+1 := by
  rw [Int.card_Icc]
  exact_mod_cast (show ((m:ℤ)+1 - (-m)).toNat = 2*m+1 by omega)

lemma diff (a : ℤ → ℝ) (m : ℕ) :
    ∑ j ∈ Icc (-(m:ℤ)) m, (a (j+1)-a j) = a (m+1) - a (-m) := by
  have e₁ : Ico (-(m:ℤ)+1) (m+1+1) = insert ((m:ℤ)+1) (Ico (-(m:ℤ)+1) (m+1)) := by
    ext; simp
  have e₂ : Ico (-(m:ℤ)) (m+1) = insert (-(m:ℤ)) (Ico (-(m:ℤ)+1) (m+1)) := by
    ext; simp; omega
  rw [sum_sub_distrib,← Ico_add_one_right_eq_Icc, sum_Ico_add',e₁,e₂,
    sum_insert (by simp),sum_insert (by simp)]
  ring

lemma vanish (C : ℝ) : Tendsto (fun m : ℕ => C / (2*m+1:ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  refine tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro m
  linarith [Nat.cast_nonneg (α := ℝ) m]

def accum (a : ℤ → ℝ) (i : ℤ) :=
  if 0 ≤ i then ∑ j ∈ range i.toNat, a j
  else -∑ j ∈ range (-i).toNat, a (-(j:ℤ)-1)

lemma accum_diff (a : ℤ → ℝ) (i : ℤ) : accum a (i+1) = accum a i + a i := by
  rcases le_or_gt 0 i with h|h
  · simp only [accum,ite_eq_left h,ite_eq_left (show 0 ≤ i+1 by omega),
      show (i+1).toNat = i.toNat+1 by omega, sum_range_succ,Int.toNat_of_nonneg h]
  · rcases eq_or_lt_of_le (show i ≤ -1 by omega) with rfl|hl
    · simp [accum]
    · simp only [accum,ite_eq_right (show ¬ 0 ≤ i+1 by omega),ite_eq_right h.not_ge,
        show (-i).toNat = (-(i+1)).toNat+1 by omega, sum_range_succ,
        show (-(((-(i+1)).toNat:ℕ):ℤ)-1) = i by omega]
      ring

theorem round_density {a : ℤ → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    {b : ℝ} (h : Tendsto (avg a) atTop (𝓝 b)) :
    ∃ A : Set ℤ, HasDensity A b ∧ ∀ i ∈ A, 0 < a i := by
  let g := accum a
  let k (i) := ⌊g i⌋
  let A := {i | k i < k (i+1)}
  have hg (i) : g (i+1) = g i + a i := accum_diff a i
  have hk (i) : k i ≤ k (i+1) ∧ k (i+1) ≤ k i + 1 := by
    unfold k
    rw [hg, ← Int.floor_add_one]
    exact ⟨Int.floor_mono (le_add_of_nonneg_right (ha i).1),
      Int.floor_mono (add_le_add_right (ha i).2 _)⟩
  refine ⟨A,?_,?_⟩
  · have hc (m : ℕ) :
        (((Icc (-(m:ℤ)) m).filter (· ∈ A)).card : ℝ) = (k (m+1):ℝ) - k (-m) := by
      rw [← diff (fun j => (k j : ℝ)) m,card_filter,Nat.cast_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← Int.cast_sub]
      have := hk i
      by_cases h' : i ∈ A
      · have ht : k i < k (i+1) := h'
        simp [h',show k (i+1)-k i = 1 by omega]
      · have ht : ¬ k i < k (i+1) := h'
        simp [h',show k (i+1)-k i = 0 by omega]
    have e (m : ℕ) : avg a m = (g (m+1)-g (-m))/(2*m+1) := by
      rw [avg,← diff]
      simp_rw [hg,add_sub_cancel_left]
    have h₁ : Tendsto (fun m => avg a m - 1/(2*m+1:ℝ)) atTop (𝓝 b) := by
      simpa using h.sub (vanish 1)
    have h₂ : Tendsto (fun m => avg a m + 1/(2*m+1:ℝ)) atTop (𝓝 b) := by
      simpa using h.add (vanish 1)
    unfold HasDensity
    convert (show Tendsto (fun m : ℕ => (((Icc (-(m:ℤ)) m).filter (· ∈ A)).card : ℝ) / (2*m+1)) atTop (𝓝 b) from ?_) using 1
    · funext m
      congr 4
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
    · intro m
      dsimp only
      rw [e,hc,← sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold k
      linarith [Int.lt_floor_add_one (g (m+1)),Int.floor_le (g (-m))]
    · intro m
      dsimp only
      rw [e,hc,← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold k
      linarith [Int.floor_le (g (m+1)),Int.lt_floor_add_one (g (-m))]
  · intro i hi
    change ⌊g i⌋ < ⌊g (i+1)⌋ at hi
    have hh := Int.floor_mono.reflect_lt hi
    rw [hg] at hh
    linarith

end Density
end
end Shannon
