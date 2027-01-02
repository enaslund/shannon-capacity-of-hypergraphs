module

public import Shannon.Slopes

@[expose] public section

/-!
# Repeated primitives of a table

The kth primitive is multiplied by (k+1)! n^k. At knots all
coefficients then have the same denominator as the original entries.
-/

namespace Shannon.Spline
noncomputable section
open Set MeasureTheory intervalIntegral

variable (f : Spline)

def integral (f : Spline) : ℕ → ℝ → ℝ
  | 0 => f.val
  | k+1 => fun x => ∫ t in (-0.5)..x, integral f k t

lemma derive_aux {k} (hc : Continuous (f.integral k)) (x : ℝ) :
    HasDerivAt (f.integral (k+1)) (f.integral k x) x :=
  integral_hasDerivAt_right (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt

@[fun_prop] lemma integral_cont (k) : Continuous (f.integral k) := by
  induction k with
  | zero => exact f.continuous
  | succ k ih => exact continuous_iff_continuousAt.mpr fun x => (f.derive_aux ih x).continuousAt

lemma derive (k x) : HasDerivAt (f.integral (k+1)) (f.integral k x) x :=
  f.derive_aux (f.integral_cont k) x

def scaled (k : ℕ) (x : ℝ) :=
  ((k+1).factorial:ℝ)*f.n^k*f.integral k x

@[simp] lemma scaled_zero (x) : f.scaled 0 x = f.val x := by simp [scaled,integral]
@[simp] lemma scaled_start (k) : f.scaled (k+1) (-0.5) = 0 := by simp [scaled,integral]

@[fun_prop] lemma scaled_cont (k) : Continuous (f.scaled k) := by unfold scaled; fun_prop

lemma scaled_deriv (k x) :
    HasDerivAt (f.scaled (k+1)) (((k:ℝ)+2)*f.n*f.scaled k x) x := by
  apply ((f.derive k x).const_mul (((k+1+1).factorial:ℝ)*f.n^(k+1))).congr_deriv
  rw [scaled,Nat.factorial_succ]
  push_cast
  ring

def loc (i : ℕ) (u : ℝ) := knot f.n i+u/f.n

lemma loc_step (i) : f.loc i 1 = knot f.n (i+1) := by unfold loc knot; push_cast; ring
@[simp] lemma loc_zero (i) : f.loc i 0 = knot f.n i := by simp [loc]
lemma loc_eq (x) (i : ℕ) : f.loc i (f.index x-i) = x := by
  apply f.index_mono.injective
  unfold loc index knot
  have h := f.positive
  field_simp
  ring

lemma loc_blend (i u) :
    f.loc i u = blend u (knot f.n i) (knot f.n (i+1)) := by
  unfold loc knot blend; push_cast; ring

def diff (i : ℕ) := if i < f.n then f.rise i else 0
def within (i : ℕ) (u : ℝ) := 0 ≤ u ∧ (u ≤ 1 ∨ i = f.n)

lemma local_value {i u} (hi : i ≤ f.n) (hu : f.within i u) :
    f.scaled 0 (f.loc i u) = f.v i + f.diff i*u := by
  rw [scaled_zero,diff]
  rcases hi.eq_or_lt with rfl|h
  · rw [ite_eq_right (lt_irrefl _),f.right (by
      rw [loc,f.last]; exact le_add_of_nonneg_right (div_nonneg hu.1 f.positive.le))]
    ring
  rw [ite_eq_left h,f.loc_blend,f.piece h ⟨hu.1,hu.2.resolve_right h.ne⟩,blend,rise]
  ring

lemma advance {i k : ℕ} {F : ℝ → ℝ} (hf : F 0 = f.scaled (k+1) (knot f.n i))
    (hd : ∀ u, f.within i u → HasDerivAt F (((k:ℝ)+2)*f.scaled k (f.loc i u)) u)
    {u} (hu : f.within i u) :
    f.scaled (k+1) (f.loc i u) = F u := by
  let G := fun t => f.scaled (k+1) (f.loc i t)
  let g := fun t => ((k:ℝ)+2)*f.scaled k (f.loc i t)
  have hg : Continuous g := by unfold g loc; fun_prop
  have hh (t) : HasDerivAt G (g t) t := by
    have hh : HasDerivAt (f.loc i) (1/(f.n:ℝ)) t :=
      ((hasDerivAt_id' t).div_const _).const_add _
    apply ((f.scaled_deriv k _).comp t hh).congr_deriv
    unfold g
    have := f.positive
    field_simp
  have hl : ∀ t ∈ uIcc 0 u, f.within i t := by
    rw [uIcc_of_le hu.1]
    exact fun t ht => ⟨ht.1,hu.2.imp_left ht.2.trans⟩
  have he := integral_eq_sub_of_hasDerivAt (f := G) (f' := g)
    (fun t _ => hh t) (hg.intervalIntegrable 0 u)
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun t ht => hd t (hl t ht))
    (hg.intervalIntegrable 0 u),hf] at he
  simp only [G,loc_zero] at he
  exact (sub_left_inj.mp he).symm

end
end Shannon.Spline
