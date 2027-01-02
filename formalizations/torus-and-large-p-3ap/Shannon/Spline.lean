module

public import Shannon.ReserveChord

@[expose] public section

/-!
# Linear splines

A table on [-1/2,1/2] is continued by constants at the ends.
We use sums of clipped linear functions to keep monotonicity and
continuity transparent.
-/

namespace Shannon
noncomputable section
open Finset Set

structure Spline where
  n : ℕ
  pos : 0 < n
  v : ℕ → ℝ

namespace Spline
variable (f : Spline)

def index (x : ℝ) := f.n*(x+1/2)
def clip (x : ℝ) := min 1 (max 0 x)
def rise (i : ℕ) := f.v (i+1)-f.v i

def val (x : ℝ) := f.v 0 + ∑ i ∈ range f.n, f.rise i * clip (f.index x-i)

lemma positive : (0:ℝ) < f.n := by exact_mod_cast f.pos
lemma clip_mono : Monotone clip := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)
lemma clip_zero {x} (h : x ≤ 0) : clip x = 0 := by simp [clip,max_eq_left h]
lemma clip_full {x} (h : 1 ≤ x) : clip x = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

lemma index_mono : StrictMono f.index :=
  fun _ _ h => mul_lt_mul_of_pos_left (by linarith) f.positive

@[fun_prop]
lemma continuous : Continuous f.val := by unfold val index clip; fun_prop

lemma idx_knot (i) : f.index (knot f.n i) = i := by
  unfold index knot
  rw [sub_add_cancel,mul_div_cancel₀ _ f.positive.ne']

lemma last : knot f.n f.n = 0.5 := by unfold knot; rw [div_self f.positive.ne']; norm_num

lemma idx_blend (v x y) :
    f.index (blend v x y) = blend v (f.index x) (f.index y) := by
  unfold index blend; ring

lemma idx_part (i v) :
    f.index (blend v (knot f.n i) (knot f.n (i+1))) = i+v := by
  rw [idx_blend,idx_knot,idx_knot,blend]; push_cast; ring

lemma segment {x : ℝ} (hx : x ∈ Icc (-0.5:ℝ) 0.5) :
    ∃ i < f.n, ∃ v ∈ Icc (0:ℝ) 1, x = blend v (knot f.n i) (knot f.n (i+1)) := by
  rcases hx.2.eq_or_lt with rfl|hu
  · refine ⟨f.n-1,by have := f.pos; omega,1,⟨by norm_num,le_rfl⟩,?_⟩
    rw [blend,Nat.sub_add_cancel f.pos,f.last]; ring
  have hu' : f.index x < f.n := by rw [← f.idx_knot f.n,f.last]; exact f.index_mono hu
  have hl : 0 ≤ f.index x := mul_nonneg f.positive.le (by linarith [hx.1])
  let j := ⌊f.index x⌋₊
  have hj : j < f.n := (Nat.floor_lt hl).mpr hu'
  refine ⟨j,hj,f.index x-j,⟨sub_nonneg.mpr (Nat.floor_le hl),?_⟩,?_⟩
  · linarith [show f.index x < j+1 from Nat.lt_floor_add_one _]
  exact f.index_mono.injective (by rw [idx_part,add_sub_cancel])

lemma clipped_sum {n i : ℕ} (hi : i < n) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (v : ℕ → ℝ) :
    (∑ j ∈ range n, (v (j+1)-v j)*clip (i+u-j)) =
      (v i-v 0) + (v (i+1)-v i)*u := by
  rw [← sum_range_sub v i]
  have he (j : ℕ) : (v (j+1)-v j)*clip (i+u-j) =
      (if j < i then v (j+1)-v j else 0) +
      (if j = i then (v (j+1)-v j)*u else 0) := by
    rcases lt_trichotomy j i with h|rfl|h
    · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      rw [clip_full (by linarith [hu.1]),ite_eq_left h,ite_eq_right h.ne]; ring
    · simp [clip,max_eq_right hu.1,min_eq_right hu.2]
    have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    rw [clip_zero (by linarith [hu.2]),ite_eq_right h.not_gt,ite_eq_right h.ne']; ring
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hi),← sum_filter]
  rw [show (range n).filter (· < i) = range i by ext; simp; omega]

lemma piece {i} (hi : i < f.n) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    f.val (blend u (knot f.n i) (knot f.n (i+1))) = blend u (f.v i) (f.v (i+1)) := by
  unfold val rise
  rw [idx_part,clipped_sum hi hu]
  unfold blend; ring

lemma right {x : ℝ} (hx : 0.5 ≤ x) : f.val x = f.v f.n := by
  have ht : (f.n:ℝ) ≤ f.index x := by
    rw [← f.idx_knot f.n,f.last]; exact f.index_mono.monotone hx
  have he (i) (hi : i ∈ range f.n) :
      f.rise i * clip (f.index x-i) = f.v (i+1)-f.v i := by
    have hl : (i:ℝ)+1 ≤ f.n := by exact_mod_cast mem_range.mp hi
    rw [clip_full (by linarith),mul_one]; rfl
  rw [val,sum_congr rfl he,sum_range_sub,add_sub_cancel]

lemma left {x : ℝ} (hx : x ≤ -0.5) : f.val x = f.v 0 := by
  have ht : f.index x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos f.positive.le (by linarith)
  unfold val
  rw [sum_eq_zero,add_zero]
  intro i _
  rw [clip_zero (by linarith [Nat.cast_nonneg (α := ℝ) i]),mul_zero]

variable {f : Spline} {M K x y v : ℝ}

def Increasing (f : Spline) := ∀ i < f.n, 0 ≤ f.rise i

lemma Increasing.mono (h : f.Increasing) : Monotone f.val := by
  intro x y hxy
  unfold val
  exact add_le_add_right (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (clip_mono (by linarith [f.index_mono.monotone hxy]))
      (h i (mem_range.mp hi))) _

lemma Increasing.bounds (h : f.Increasing) (x) : f.val x ∈ Icc (f.v 0) (f.v f.n) := by
  constructor
  · rcases le_total x (-0.5) with hx|hx
    · exact (f.left hx).ge
    simpa only [f.left (le_refl (-0.5))] using h.mono hx
  rcases le_total x 0.5 with hx|hx
  · simpa only [f.right (le_refl 0.5)] using h.mono hx
  exact (f.right hx).le

end Spline
end
end Shannon
