module

public import CompleteGraph.Arms.Realize

@[expose] public section

/-!
# Complete-arm upper bound

The common list has one price 1 and n−1 prices exp r. Each side has
two groups at exp v, two at its reciprocal and n−4 at one. The two
side lists use opposite prices at the same index.
-/

noncomputable section
namespace Shannon.Complete.Arms
open Real Finset

variable {m : ℕ} {R U : Type} [Field R] [Fintype U] [DecidableEq U]

def initial (r : ℝ) (l : Letter m) : ℝ := l.elim 0 fun _ => r

def side (v : ℝ) (j : Letter m) : ℝ :=
  slots (fun _ => v) (fun _ => -v) (fun _ => 0) j

theorem common_cost (m : ℕ) (r : ℝ) :
    ∑ l : Letter m, exp (initial r l) = 1 + ((m:ℝ)+3) * exp r := by
  rw [Fintype.sum_option]
  simp [initial,Affine,Active]
  ring

theorem side_cost (m : ℕ) (v : ℝ) (U : Type) [Fintype U] :
    ∑ j : Letter m × U, exp (side v j.1) =
      (Fintype.card U:ℝ) * ((m:ℝ) + 2*exp v + 2*exp (-v)) := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  congr 1
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option,Fin.sum_univ_succ]
  simp [side,slots]
  ring

variable (G : Affine m → Matrix U U R)

def budget {s r v a b : ℝ} (hs : s < 1) (hv : 0 ≤ v)
    (pay : 0 ≤ s*r+(1-s)*v)
    (small : 1 + ((m:ℝ)+3) * exp r ≤ exp a)
    (large : (m:ℝ) + 2*exp v + 2*exp (-v) ≤ exp b) :
    Budget (test G) s ((1-s)/2) a b where
  A := initial r
  B j := side v j.1
  C k := side (-v) k.1
  small := (common_cost m r).trans_le small
  left := (side_cost m v U).trans_le (by gcongr)
  right := (side_cost m (-v) U).trans_le (by
    rw [neg_neg,add_right_comm]
    exact mul_le_mul_of_nonneg_left large (by positivity))
  paid l j k nz := by
    have ne : coefficient G l j.1 k.1 ≠ 0 := by
      intro e
      apply nz
      simp [test,e]
    rcases support G ne with ⟨rfl,h⟩ | ⟨⟨p,ep⟩,⟨q,eq⟩⟩
    · have f (i : Letter m) : side (-v) i = -side v i := by
        rcases i with _|(_|(_|i))
        · rfl
        · rfl
        · rfl
        · cases i using Fin.cases <;> simp [side,slots]
      rw [f,h,show initial r (none : Letter m) = 0 by rfl]
      linarith
    · rw [ep,eq,show side v (anchor m p) = v by cases p <;> rfl,
        show side (-v) (some (pivot m q)) = - -v by cases q <;> rfl,neg_neg]
      cases l with
      | some l => change 0 ≤ s*r + _ + _; linarith
      | none => change 0 ≤ s*0 + _ + _; linarith [mul_nonneg (sub_nonneg.mpr hs.le) hv]

end Shannon.Complete.Arms

namespace Shannon.Complete
open Arms Real

/-- A form useful for certifying concrete prices with directed rounding. -/
theorem arm_prices {n : ℕ} (hn : 4 ≤ n) {s r v a b : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hv : 0 ≤ v) (pay : 0 ≤ s*r+(1-s)*v)
    (small : 1 + ((n:ℝ)-1) * exp r ≤ exp a)
    (large : (n:ℝ) - 4 + 2*exp v + 2*exp (-v) ≤ exp b) :
    k n ≤ exp (s*a+(1-s)*b) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
  obtain ⟨R,U,_,_,_,_,G,h⟩ := frame m
  rw [Nat.cast_add,Nat.cast_ofNat,show (m:ℝ)+4-1 = m+3 by ring] at small
  rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right] at large
  have H := (budget G hs' hv pay small large).upper hs (by linarith) (by ring) h.fitted
    (Fintype.equivFinOfCardEq (card_letter m)).symm.toEmbedding
  convert H using 2
  ring

/-- The matrix bound for complete triples, with common exponent s and side price a. -/
theorem clifford {n : ℕ} (hn : 4 ≤ n) {s a : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ha : 1 ≤ a) :
    k n ≤ (1 + ((n:ℝ)-1) * a^(-(1-s)/s))^s *
      ((n:ℝ) - 4 + 2*a + 2/a)^(1-s) := by
  have pa : 0 < a := by linarith
  have nn : (4:ℝ) ≤ n := by exact_mod_cast hn
  have q : 0 ≤ (n:ℝ)-4 := by linarith
  have t : 0 ≤ (n:ℝ)-1 := by linarith
  have p : 0 < 1 + ((n:ℝ)-1) * a^(-(1-s)/s) := by positivity
  have z : 0 < (n:ℝ) - 4 + 2*a + 2/a := by positivity
  rw [rpow_def_of_pos p,rpow_def_of_pos z,← exp_add,mul_comm _ s,mul_comm _ (1-s)]
  apply arm_prices hn (r := log a * (-(1-s)/s)) hs hs' (log_nonneg ha)
  · apply le_of_eq
    field_simp
    ring
  · rw [exp_log p,rpow_def_of_pos pa]
  · rw [exp_log z,exp_neg,exp_log pa,div_eq_mul_inv]

end Shannon.Complete
