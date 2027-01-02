module

public import Shannon.Mix
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Iterated integrals

Index zero is the function itself. At each higher index we need
an antiderivative of the preceding one. Keeping the whole sequence
lets us do the successive interval convolutions in exact arithmetic.
-/

namespace Shannon
open Set MeasureTheory intervalIntegral
abbrev Jet (R : Type) := ℕ → R → R

namespace Jet

section
variable {R : Type} [Field R]

def flat (c : R) : Jet R := fun n x => c*x^n/(n.factorial : R)

def shift (F : Jet R) (a b : R) : Jet R :=
  fun n x => F n (a*x+b) / a^n

def prim (F : Jet R) : Jet R := fun n => F (n+1)

def anchor (x : R) : ℕ → Jet R → R → R
  | 0, F => F 0
  | n+1, F => anchor x n (prim F - flat (F 1 x))

variable [LinearOrder R]

def above (s : Bool) (x : R) (F : Jet R) : Jet R :=
  fun n y => if (if s then x < y else x ≤ y) then anchor x n F y else 0

def stop (L w : R) (F : Jet R) : Jet R :=
  above true 0 F - above false L F + above true L (flat w)

lemma stop_zero (F : Jet R) (w L x : R) (hL : 0 < L) :
    stop L w F 0 x = if x ∈ Ioo 0 L then F 0 x else if L < x then w else 0 := by
  simp only [stop,above,flat,anchor,ite_true,ite_false,Bool.false_eq_true,
    Pi.add_apply,Pi.sub_apply,mem_Ioo,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  split_ifs <;> grind

end

def Valid (F : Jet ℝ) :=
  ∀ n, Mesh.LocalInt (F n) ∧ ∀ a b, (∫ t in a..b, F n t) = F (n+1) b - F (n+1) a

namespace Valid
variable {F G : Jet ℝ}

lemma constant (w : ℝ) : Valid (flat w) := by
  intro n
  refine ⟨fun a b => (by unfold flat; fun_prop : Continuous (flat w n)).intervalIntegrable _ _,?_⟩
  intro a b
  unfold flat
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma add (h : Valid F) (k : Valid G) : Valid (F+G) := by
  intro n
  refine ⟨fun a b => ((h n).1 a b).add ((k n).1 a b),?_⟩
  intro a b
  simp only [Pi.add_apply]
  rw [integral_add ((h n).1 _ _) ((k n).1 _ _),(h n).2,(k n).2]
  ring

lemma sub (h : Valid F) (k : Valid G) : Valid (F-G) := by
  intro n
  refine ⟨fun a b => ((h n).1 a b).sub ((k n).1 a b),?_⟩
  intro a b
  simp only [Pi.sub_apply]
  rw [integral_sub ((h n).1 _ _) ((k n).1 _ _),(h n).2,(k n).2]
  ring

lemma mul (h : Valid F) (w : ℝ) : Valid (fun n x => w * F n x) := by
  intro n
  refine ⟨fun a b => ((h n).1 a b).const_mul w,?_⟩
  intro a b
  rw [intervalIntegral.integral_const_mul,(h n).2,mul_sub]

lemma moved (h : Valid F) {a : ℝ} (ha : a ≠ 0) (b : ℝ) : Valid (shift F a b) := by
  intro n
  constructor
  · intro x y
    have hi := ((h n).1 (a*x+b) (a*y+b)).comp_add_right b
    rw [add_sub_cancel_right,add_sub_cancel_right] at hi
    have hj := hi.comp_mul_left (c := a)
    rw [mul_div_cancel_left₀ _ ha,mul_div_cancel_left₀ _ ha] at hj
    exact hj.div_const _
  intro x y
  unfold shift
  rw [intervalIntegral.integral_div,integral_comp_mul_add _ ha,smul_eq_mul,(h n).2,pow_succ]
  field_simp

lemma integral (h : Valid F) : Valid (prim F) := fun n => h (n+1)

lemma anchored (h : Valid F) (x) : Valid (fun n => anchor x n F) := by
  intro n
  induction n generalizing F with
  | zero =>
    refine ⟨(h 0).1,fun a b => ?_⟩
    simp [anchor,prim,flat,(h 0).2]
  | succ n ih => exact ih (h.integral.sub (constant _))

lemma over (h : Valid F) (s : Bool) (x : ℝ) : Valid (above s x F) := by
  let G : Jet ℝ := fun n => anchor x n F
  have he (n) : G (n+1) x = 0 := by
    unfold G
    induction n generalizing F with
    | zero => simp [anchor,prim,flat]
    | succ n ih => exact ih (h.integral.sub (constant _))
  have hg : Valid G := h.anchored x
  intro n
  have hi : Mesh.LocalInt (above s x F n) := by
    intro a b
    rw [intervalIntegrable_iff]
    have hh := intervalIntegrable_iff.mp ((hg n).1 a b)
    cases s
    · exact hh.indicator (measurableSet_Ici (a := x))
    exact hh.indicator (measurableSet_Ioi (a := x))
  refine ⟨hi,?_⟩
  have hp (y : ℝ) : (∫ t in x..y, above s x F n t) = above s x F (n+1) y := by
    rcases le_or_gt y x with hl|hl
    · rw [integral_symm,integral_congr_Ioo_of_le (g := fun _ => 0) hl ?_,
        intervalIntegral.integral_zero,neg_zero]
      · rcases hl.eq_or_lt with rfl | hh
        · have hz : anchor y (n+1) F y = 0 := he _
          cases s <;> simp [above,hz]
        cases s <;> simp [above,not_lt.mpr hl,not_le.mpr hh]
      intro t ht
      cases s <;> simp [above,not_le.mpr ht.2,not_lt.mpr ht.2.le]
    rw [integral_congr_Ioo_of_le (g := G n) hl.le ?_,(hg n).2,he,sub_zero]
    · simp [above,hl,hl.le,G]
    intro t ht
    simp [above,ht.1,ht.1.le,G]
  intro a b
  rw [← hp a,← hp b,← integral_add_adjacent_intervals (hi x a) (hi a b),add_sub_cancel_left]

lemma stopped (h : Valid F) (L w : ℝ) : Valid (stop L w F) :=
  ((h.over true 0).sub (h.over false L)).add ((constant w).over true L)

end Valid
end Jet
end Shannon
