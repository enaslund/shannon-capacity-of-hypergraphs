module

public import Shannon.Contacts

@[expose] public section

/-!
# Supporting lines for the signed valuation

Keep both arm coefficients when adjoining a position. Interchanging the
arms lets us put the larger coefficient on the branch containing the new
copy of the center. All finite sequences give lower bounds on one common
coefficient for the center at equal arms.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target

variable {V : Global cap}

/-- The difference between the two arm coefficients is `t`. -/
def Line (V : Global cap) (d t : ℝ) : Prop :=
  t ∈ Set.Icc (0:ℝ) 1 ∧ ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
    d*a + (1+t)/2*b + (1-t)/2*c ≤ A V a b c

lemma Line.start (V : Global cap) : Line V 0 1 := by
  refine ⟨⟨zero_le_one,le_rfl⟩,?_⟩
  intro a b c _ _ _
  have h : b ≤ A V a b c := signed.lower V ![_,_,_] 1
  linarith

theorem Line.step {d t : ℝ} (h : Line V d t) (u : Contact V) :
    Line V (u.y*d + (1-u.p)*u.v*((1+t)/2)) (|1-2*u.p| * t) := by
  have ht := h.1.1
  have ht' := h.1.2
  have hp := u.p_pos
  have hp' := u.p_lt
  have hv := u.vp
  have hy := u.yp
  have ht₁ : |1-2*u.p| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  refine ⟨⟨by positivity,(mul_le_mul_of_nonneg_right ht₁ ht).trans (by linarith)⟩,?_⟩
  intro a b c ha hb hc
  have step (b c : ℝ) (h₁ : 0 < b) (h₂ : 0 < c) :
      (u.y*d + (1-u.p)*u.v*((1+t)/2))*a + (1+(1-2*u.p)*t)/2*b +
      (1-(1-2*u.p)*t)/2*c ≤ A V a b c := by
    have e := add_pos (mul_pos hv ha) h₁
    have h₃ := h.2 ha (sp (a := u.v*c) V e) (sp (a := u.v*b) V h₂)
    have w := mul_le_mul_of_nonneg_left (h₃.trans (signed_step V ha h₁ h₂ hv)) hy.le
    rw [u.value,← mul_assoc,mul_one_div,div_self hy.ne',one_mul] at w
    have p := mul_le_mul_of_nonneg_left (u.normalized h₂.le e)
      (show 0 ≤ (1+t)/2 by linarith)
    have q := mul_le_mul_of_nonneg_left (u.normalized h₁.le h₂)
      (show 0 ≤ (1-t)/2 by linarith)
    linarith only [p,q,w]
  rcases le_total 0 (1-2*u.p) with hs|hs
  · rw [abs_of_nonneg hs]
    exact step b c hb hc
  · rw [abs_of_nonpos hs,A_swap V a b c]
    linarith only [step c b hc hb]

def rates (V : Global cap) : Set ℝ := {d | ∃ t, Line V d t}

def rate (V : Global cap) := sSup (rates V)

theorem rate_le (V : Global cap) : rate V ≤ 1 := by
  apply csSup_le (show (rates V).Nonempty from ⟨0,1,Line.start V⟩)
  rintro d ⟨t,h⟩
  linarith only [h.2 zero_lt_one zero_lt_one zero_lt_one,A_total V]

theorem Line.le_rate {d t : ℝ} (h : Line V d t) : d ≤ rate V := by
  refine le_csSup ?_ (show d ∈ rates V from ⟨_,h⟩)
  refine ⟨1,?_⟩
  rintro r ⟨s,g⟩
  linarith only [g.2 zero_lt_one zero_lt_one zero_lt_one,A_total V]

theorem rate_lower (V : Global cap) : 1/4 ≤ rate V := by
  obtain ⟨u,hu⟩ := Contact.exists_at V (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hv : 1/2 ≤ u.v := (le_div_iff₀ u.yp).mpr (by linarith [u.y_le,u.px])
  have h := ((Line.start V).step u).le_rate
  rw [hu] at h
  linarith

theorem rate_line (V : Global cap) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rate V * a + b ≤ A V a b b := by
  rw [← le_sub_iff_add_le,← le_div_iff₀ ha]
  apply csSup_le (show (rates V).Nonempty from ⟨0,1,Line.start V⟩)
  rintro d ⟨t,h⟩
  rw [le_div_iff₀ ha]
  linarith only [h.2 ha hb hb]

end Shannon.Axial
