module

public import Shannon.Arithmetic
public import Shannon.Rows

@[expose] public section

/-!
# Ordered gates and factor prices
Every interior frequency is encoded by a numerator in units of 10⁻¹².
An out-of-range numerator retains the doubled input.
-/

namespace Shannon.Ledger

open Tensor (Global Graph)

noncomputable def freq (i : ℕ) : ℝ := (i:ℝ) / 10^12
def frac (i : ℕ) : ℚ := (i:ℚ) / 10^12
@[simp] theorem cast_frac (i : ℕ) : (frac i : ℝ) = freq i := by
  simp [frac,freq]

lemma freq_ok {i : ℕ} (hi : 0 < i ∧ i < 10^12) : freq i ∈ Set.Ioo (0:ℝ) 1 := by
  have hi' : (i : ℝ) < 10^12 := by exact_mod_cast hi.2
  exact ⟨div_pos (by exact_mod_cast hi.1) (by norm_num),(div_lt_one (by norm_num)).mpr hi'⟩

structure Good {T : Graph} (V : Global T) (h x : ℝ → ℝ) (φ : ℕ → ℝ) : Prop where
  M : MinProfile (Binary.s V) h x
  zero : φ 0 = 1
  hval : ∀ i, φ (2*i+10) = h (freq i)
  xval : ∀ i, φ (2*i+11) = x (freq i)

variable {T : Graph} {V : Global T} {h x : ℝ → ℝ} {φ : ℕ → ℝ}
    {e f : Expr} {a b : ℝ}

theorem good_prices (M : MinProfile (Binary.s V) h x) (t u m z p n : ℝ) :
    Good V h x (prices h x t u m z p n) := by
  refine ⟨M,rfl,?_,?_⟩
  · intro i
    rw [prices]
    simp only [show (2*i+10-10)/2 = i by omega,show (2*i+10)%2 = 0 by omega,ite_true,freq]
    all_goals omega
  · intro i
    rw [prices]
    simp only [show (2*i+11-10)/2 = i by omega,show (2*i+11)%2 ≠ 0 by omega,ite_false,freq]
    all_goals omega

def Est (φ : ℕ → ℝ) (e : Expr) (a : ℝ) : Prop := 0 < a ∧ value φ e ≤ rightBound a

def gate (i : ℕ) (a b : Expr) : Expr :=
  if 0 < i ∧ i < 10^12 then
    add (unit (2*i+10)) (add (scale (frac i) a) (scale (1-frac i) b))
  else a

lemma Est.one (φ : ℕ → ℝ) : Est φ [] 1 := ⟨one_pos,by simp [value,rightBound]⟩

lemma Est.mul (A : Est φ e a) (B : Est φ f b) : Est φ (add e f) (a*b) := by
  refine ⟨mul_pos A.1 B.1, ?_⟩
  rw [value_add,rightBound,Real.log_mul A.1.ne' B.1.ne',add_div]
  exact add_le_add A.2 B.2

lemma Est.gate (G : Good V h x φ) (i : ℕ) (A : Est φ e a) (B : Est φ f b) :
    Est φ (Ledger.gate i e f) (Binary.S V a b) := by
  have ha := Six.Estimate.input (V := V) (h := h) A.1 A.2
  have hb := Six.Estimate.input (V := V) (h := h) B.1 B.2
  unfold Ledger.gate
  split
  next hi =>
    simpa only [value_add,value_unit,value_scale,Rat.cast_sub,Rat.cast_one,cast_frac,G.hval,
      ← add_assoc,Est] using (Six.Estimate.ordered (freq_ok hi) ha hb).sound G.M
  exact (Six.Estimate.single ha B.1).sound G.M

lemma Est.mix (h : φ 0 = 1) (i : ℕ) (A : Est φ e a) (B : Est φ f b) :
    Est φ (mixture (min i (10^12)) e f) (a+b) :=
  ⟨add_pos A.1 B.1,mixture_le h (min_le_right _ _) A.1 B.1 A.2 B.2⟩

lemma Est.num (h : φ 0 = 1) (n : ℕ) (hn : 0 < n) :
    Est φ (constQ (lg n 1)) (n:ℝ) := by
  refine ⟨by exact_mod_cast hn,?_⟩
  rw [value_constQ h]
  simpa using lg_le n 1 hn one_pos

end Shannon.Ledger
