module

public import Shannon.LogTangent

@[expose] public section

/-!
# Pricing a product root

A terminal of value w satisfies uⁿ v ≤ wⁿ⁺¹. The certificate supplies
an integer reference for w. Checking its power is enough to use the
same packed linear combination as for a sum, with weights n and 1.
-/

namespace Shannon.Tangent.Price

def root (n r : ℕ) (a b : Price) : Price :=
  if a.ref == 0 || b.ref == 0 || denom ≤ max a.terms.top b.terms.top ||
      a.ref^n * b.ref < r^(n+1) then ⟨0,zero,0⟩ else
    ⟨r,combine n 1 a.terms b.terms,max a.fee b.fee + allowance⟩

private lemma lower_log {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) {n : ℕ}
    (h : u^n * v ≤ w^(n+1)) :
    (n:ℝ) * Real.log u + Real.log v ≤ (n+1:ℝ) * Real.log w := by
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hv.ne', Real.log_pow, Real.log_pow,
    Nat.cast_add, Nat.cast_one] at l
  exact l

private lemma reference {a b r n : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h : r^(n+1) ≤ a^n * b) :
    ((n:ℝ)+1) * Real.log (r/(scale:ℝ)) ≤
      n * Real.log (a/(scale:ℝ)) + Real.log (b/(scale:ℝ)) := by
  have hs := scale_pos
  have e : ((r:ℝ)/scale)^(n+1) ≤ ((a:ℝ)/scale)^n * (b/(scale:ℝ)) := by
    rw [div_pow,div_pow,div_mul_div_comm,pow_succ (scale:ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h
  have l := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_add, Nat.cast_one] at l
  exact l

set_option maxHeartbeats 800000 in
lemma Valid.root {x : ℕ → ℝ} (hx : Bounded x) {a b : Price} {u v w : ℝ}
    {n : ℕ} (r : ℕ) (ha : Valid x a u) (hb : Valid x b v) (hw : 0 < w)
    (h : u^n * v ≤ w^(n+1)) : Valid x (root n r a b) w := by
  refine ⟨hw,?_⟩
  unfold Price.root
  split
  · simp
  next e =>
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or,not_le,not_lt] at e
    have ha' := Nat.pos_of_ne_zero e.1.1.1
    have hb' := Nat.pos_of_ne_zero e.1.1.2
    obtain ⟨g,hg,eg⟩ := ha.2 ha'
    obtain ⟨k,hk,ek⟩ := hb.2 hb'
    obtain ⟨z,hz,d⟩ := hg.combine hx hk e.1.2 (show 0 < n+1 from Nat.succ_pos n)
    intro hr
    refine ⟨z,hz,?_⟩
    have h₁ := (sub_le_sub_left (Nat.cast_le (α := ℝ) |>.mpr (le_max_left a.fee b.fee)) g).trans eg
    have h₂ := (sub_le_sub_left (Nat.cast_le (α := ℝ) |>.mpr (le_max_right a.fee b.fee)) k).trans ek
    have l := lower_log ha.1 hb.1 h
    have m := reference ha' hb' hr e.2
    simp only [Nat.cast_one, one_mul] at d
    rw [Nat.cast_add]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n+1)
    linarith only [d,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n),h₂,
      mul_le_mul_of_nonneg_left l scale_pos.le,mul_le_mul_of_nonneg_left m scale_pos.le]

end Shannon.Tangent.Price
