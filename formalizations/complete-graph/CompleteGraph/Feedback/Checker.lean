module

public import CompleteGraph.Feedback.Section
public import CompleteGraph.Feedback.Opposite
public import CompleteGraph.LogBounds

@[expose] public section

/-!
# Using extra inequalities under a hypothetical upper bound

The ordinary comparison trees work for every target. The additional
charges are justified only for contacts of a valuation with S(t,1) ≤ g.
Applying the calculation to a valuation exact at (t,1) rules out F(t) ≤ g.
-/

namespace Shannon.Complete.Feedback
open Tensor Target Real Profiles Flower.Wide Flower.Stream

def Cut (t g : ℝ) (a b r : ℕ) : Prop :=
  ∀ {T : Graph} (V : Global T), S V t 1 ≤ g → ∀ x y : ℝ,
    0 ≤ x → (r:ℝ)/10^6 ≤ y → S V x y = 1 →
    (a:ℝ)/10^12*x + (b:ℝ)/10^12*y ≤ 1

variable {a b r : ℕ} {t g u f : ℝ}

theorem cut (hu : 0 < u) (ht : u < t) (hf : f ≤ F u) (h0 : 0 < f)
    (hr : 1 < (r:ℝ)/10^6*f)
    (ha : (t-u)*((a:ℝ)/10^12) ≤ g-f) (hb : (t-u)*((b:ℝ)/10^12) ≤ f*t-u*g) :
    Cut t g a b r := by
  intro T V hs x y hx hy he
  have h := hr.trans_le (mul_le_mul_of_nonneg_right hy h0.le)
  have h' : 0 < y := pos_of_mul_pos_left (zero_lt_one.trans h) h0.le
  have z := extrapolate V hu ht hf hs hx h' he h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linarith only [z,mul_le_mul_of_nonneg_right ha hx,mul_le_mul_of_nonneg_right hb h'.le]

def extra (a b r : ℕ) (w : Book) (i : ℕ) : Quote :=
  if r*w.total i .bin ≤ w.mass i .bin 1 * 10^6 then
    Quote.ratio a (10^12) * w.atPoint i .bin 0 + Quote.ratio b (10^12) * w.atPoint i .bin 1
  else 1

variable {w : Book} {T : Graph} {bill : Bill}

theorem valid (h : Cut t g a b r) (M : Table T w) (hM : S M.V t 1 ≤ g) (i : ℕ) :
    M.Valid (extra a b r w i) 1 := by
  unfold extra
  split
  next e =>
    let x := M.x i .bin
    have he : S M.V (x 0) (x 1) = 1 := by
      have eq : (![x 0,x 1] : Fin 2 → ℝ) = x := by ext j; fin_cases j <;> rfl
      rw [S,eq]
      exact (M.law i .bin).unit
    have hy : (r:ℝ)/10^6 ≤ w.freq i .bin 1 := by
      rw [Book.freq,div_le_div_iff₀ (by norm_num) (by exact_mod_cast w.total_pos i .bin)]
      exact_mod_cast e
    have l := h M.V hM _ _ (M.pos i .bin 0).le (hy.trans ((M.law i .bin).le 1)) he
    refine Quote.Valid.mono ?_ l
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      ((Quote.Valid.ratio (m := a) (by decide : 0 < 10^12)).mul (M.point i .bin 0)).add
        ((Quote.Valid.ratio (m := b) (by decide : 0 < 10^12)).mul (M.point i .bin 1))
  exact Quote.Valid.one

theorem extra_ok (h : Cut t g a b r) (M : Table T w) (hM : S M.V t 1 ≤ g)
    (l : List (ℕ × ℕ × ℕ)) : (batch (extra a b r) w l).Sound M.wallet 0 := by
  induction l with
  | nil => exact Bill.sound_zero
  | cons v _ ih =>
    obtain ⟨n,p,i⟩ := v
    exact (((valid h M hM i).pay n p le_rfl).add ih).mono (add_zero _).le

theorem improve (ha : Proven w bill) (l : List (ℕ × ℕ × ℕ))
    {p q z : ℕ} (h : Cut t g a b r)
    (test : check w (bill.add (batch (extra a b r) w l)) p q z = true)
    (ht : 0 < t) (hg : 0 < g)
    (cost : log g < (z:ℝ)/(p+q) + (p:ℝ)/(p+q) * log t) : g < F t := by
  rw [F_exact]
  let M := Table.make w (global_exists (Binary.sun t)).some
  by_contra! hs
  have H := ((ha M).add (extra_ok h M hs l)).mono (add_zero _).le
  exact (not_lt_of_ge hs) ((log_lt_log_iff hg (ht.trans_le (s_left M.V _ _))).mp
    (cost.trans_le (line_at M H test ht)))

end Shannon.Complete.Feedback
