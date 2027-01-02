module

public import Shannon.Integrals

@[expose] public section

namespace Shannon.Spline
noncomputable section

variable (f : Spline) {i : ℕ} {u : ℝ}

/-- Normalized integral at a knot. -/
def cum (k i : ℕ) := f.scaled k (knot f.n i)

lemma cum_first (k) : f.cum (k+1) 0 = 0 := by
  rw [cum,show knot f.n 0 = -0.5 by norm_num [knot],scaled_start]

variable (hi : i ≤ f.n) (hu : f.within i u)
include hi hu

lemma local1 :
    f.scaled 1 (f.loc i u) = f.cum 1 i +
      2*f.v i*u + f.diff i*u^2 := by
  apply f.advance (k := 0) (F := fun t => f.cum 1 i +
      2*f.v i*t + f.diff i*t^2) (by simp [cum]) _ hu
  intro t ht
  rw [f.local_value hi ht]
  apply ((((hasDerivAt_id' t).const_mul (2*f.v i)).const_add (f.cum 1 i)).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul (f.diff i))).congr_deriv
  push_cast
  ring

lemma local2 :
    f.scaled 2 (f.loc i u) = f.cum 2 i +
      3*f.cum 1 i*u + 3*f.v i*u^2 + f.diff i*u^3 := by
  apply f.advance (k := 1) (F := fun t => f.cum 2 i +
      3*f.cum 1 i*t + 3*f.v i*t^2 + f.diff i*t^3) (by simp [cum]) _ hu
  intro t ht
  rw [f.local1 hi ht]
  apply (((((hasDerivAt_id' t).const_mul (3*f.cum 1 i)).const_add (f.cum 2 i)).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul (3*f.v i))).fun_add
    (((hasDerivAt_id' t).fun_pow 3).const_mul (f.diff i))).congr_deriv
  push_cast
  ring

lemma local3 :
    f.scaled 3 (f.loc i u) = f.cum 3 i +
      4*f.cum 2 i*u + 6*f.cum 1 i*u^2 + 4*f.v i*u^3 + f.diff i*u^4 := by
  apply f.advance (k := 2) (F := fun t => f.cum 3 i +
      4*f.cum 2 i*t + 6*f.cum 1 i*t^2 + 4*f.v i*t^3 + f.diff i*t^4) (by simp [cum]) _ hu
  intro t ht
  rw [f.local2 hi ht]
  apply ((((((hasDerivAt_id' t).const_mul (4*f.cum 2 i)).const_add (f.cum 3 i)).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul (6*f.cum 1 i))).fun_add
    (((hasDerivAt_id' t).fun_pow 3).const_mul (4*f.v i))).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul (f.diff i))).congr_deriv
  push_cast
  ring

lemma local4 :
    f.scaled 4 (f.loc i u) = f.cum 4 i +
      5*f.cum 3 i*u + 10*f.cum 2 i*u^2 + 10*f.cum 1 i*u^3 + 5*f.v i*u^4 + f.diff i*u^5 := by
  apply f.advance (k := 3) (F := fun t => f.cum 4 i +
      5*f.cum 3 i*t + 10*f.cum 2 i*t^2 + 10*f.cum 1 i*t^3 + 5*f.v i*t^4 + f.diff i*t^5) (by simp [cum]) _ hu
  intro t ht
  rw [f.local3 hi ht]
  apply (((((((hasDerivAt_id' t).const_mul (5*f.cum 3 i)).const_add (f.cum 4 i)).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul (10*f.cum 2 i))).fun_add
    (((hasDerivAt_id' t).fun_pow 3).const_mul (10*f.cum 1 i))).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul (5*f.v i))).fun_add
    (((hasDerivAt_id' t).fun_pow 5).const_mul (f.diff i))).congr_deriv
  push_cast
  ring

end
end Shannon.Spline
