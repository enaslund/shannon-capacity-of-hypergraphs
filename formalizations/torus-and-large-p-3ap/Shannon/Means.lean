module

public import Shannon.LossShape

@[expose] public section

/-! # Integrals with a common parameter in the unit interval -/

namespace Shannon
noncomputable section
open Set MeasureTheory intervalIntegral

@[simp] lemma blend_zero (x y) : blend 0 x y = x := by simp [blend]
@[simp] lemma blend_one (x y) : blend 1 x y = y := by simp [blend]

@[fun_prop] lemma blend_cont {X : Type} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => blend (f x) (g x) (h x)) := by unfold blend; fun_prop

lemma blend_swap (v u a b c d) :
    blend v (blend u a b) (blend u c d) = blend u (blend v a c) (blend v b d) := by
  unfold blend; ring

lemma blend_assoc (v u w a b) : blend (blend v u w) a b =
    blend v (blend u a b) (blend w a b) := by unfold blend; ring

def mean (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t

namespace mean
variable {f g : ℝ → ℝ} {v a b : ℝ}

lemma change (f : ℝ → ℝ) (a b) :
    (b-a)*mean (fun u => f (blend u a b)) = ∫ u in a..b, f u := by
  have e (u) : blend u a b = (b-a)*u+a := by unfold blend; ring
  simp only [mean,e]
  simp

lemma split (hf : Continuous f) (v : ℝ) :
    mean f = v * mean (fun t => f (blend t 0 v)) +
      (1-v) * mean (fun t => f (blend t v 1)) := by
  have hl := change f 0 v
  rw [sub_zero] at hl
  rw [hl,change,integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  rfl

lemma mono (hf : Continuous f) (hg : Continuous g) (h : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ g t) :
    mean f ≤ mean g :=
  integral_mono_on_of_le_Ioo zero_le_one (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun t ht => h t (Ioo_subset_Icc_self ht))

lemma congr (h : ∀ t ∈ Icc (0:ℝ) 1, f t = g t) : mean f = mean g :=
  integral_congr (by rw [uIcc_of_le zero_le_one]; exact h)

@[simp] lemma constant (a) : mean (fun _ => a) = a := by simp [mean]
lemma mul (a) (f) : mean (fun t => a*f t) = a*mean f := integral_const_mul a f
lemma div (a) (f) : mean (fun t => f t/a) = mean f/a := integral_div a f

lemma add (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t+g t) = mean f + mean g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma sub (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t-g t) = mean f - mean g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma mix (v) (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => blend v (f t) (g t)) = blend v (mean f) (mean g) := by
  unfold blend
  rw [add (f := fun t => (1-v)*f t) (g := fun t => v*g t)
    (continuous_const.mul hf) (continuous_const.mul hg),mul,mul]

lemma affine (x y) : mean (fun t => blend t x y) = (x+y)/2 := by
  rw [mean,(Deg.segment x y |>.mono (show 1 ≤ 5 by decide)).integrate,Deg.boole]
  unfold blend; ring

lemma margin : mean (fun t => t*(1-t)) = 1/6 := by
  have hid : Deg 1 (fun x => x) := ⟨0,_,Deg.const 1,by simp⟩
  rw [mean,(hid.mul ((Deg.const _).sub hid) |>.mono (show 2 ≤ 5 by decide)).integrate,Deg.boole]
  norm_num

end mean

namespace Spline

variable (f : Spline) (n : ℕ) (a b : ℝ)

def avg :=
  if a=b then f.integral n a else (f.integral (n+1) b-f.integral (n+1) a)/(b-a)

lemma mean_integral : mean (fun t => f.integral n (blend t a b)) = f.avg n a b := by
  by_cases he : a=b
  · simp [avg,he]
  have h := mean.change (f.integral n) a b
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => f.derive n x)
    ((f.integral_cont n).intervalIntegrable _ _)] at h
  rw [avg,ite_eq_right he,eq_div_iff (sub_ne_zero.mpr (Ne.symm he)),mul_comm]
  exact h

lemma mean_val : mean (fun t => f.val (blend t a b)) = f.avg 0 a b :=
  f.mean_integral 0 a b

end Spline
end
end Shannon
