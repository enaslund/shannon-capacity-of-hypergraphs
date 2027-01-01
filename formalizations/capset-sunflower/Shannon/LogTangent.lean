module

public import Shannon.Packed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Integer lower bounds for logarithms of positive expressions

A variable contributes its log displacement from a reference value.
Its coefficients are stored as two packed integers. At an addition
we take the tangent to log-sum-exp at the reference prices and debit
the rounding allowance proved in `Packed`.

Each comparison costs at most one. We use log x ≤ x - 1 on the
reciprocal reference to turn this into an integer inequality.
-/

namespace Shannon.Tangent

/-- A common bound for all logarithmic displacements of a certificate. -/
lemma log_gap {u v a b : ℝ} (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b)
    (ha : 0 < a) (hb : b ≤ 2 ^ radius * a) : |Real.log u - Real.log v| ≤ radius := by
  have he : (2 : ℝ) ^ radius ≤ Real.exp (radius : ℝ) := by
    have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa using (pow_le_pow_left₀ (by norm_num) h radius).trans_eq
      (Real.exp_nat_mul 1 radius).symm
  have aux (x y : ℝ) (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y) :
      Real.log x - Real.log y ≤ radius := by
    have hp := ha.trans_le hx.1
    have hq := ha.trans_le hy
    rw [← Real.log_div hp.ne' hq.ne', Real.log_le_iff_le_exp (div_pos hp hq)]
    exact ((div_le_iff₀ hq).mpr (hx.2.trans (hb.trans
      (mul_le_mul_of_nonneg_left hy (by positivity))))).trans he
  exact abs_sub_le_iff.mpr ⟨aux _ _ hu hv.1, aux _ _ hv hu.1⟩

variable {x : ℕ → ℝ} (hx : Bounded x)

/-- A reference numerator, coefficients, and the accumulated rounding allowance. -/
structure Price where
  ref : ℕ
  terms : Columns
  fee : ℕ

namespace Price

def fixed (a b : ℕ) : Price := ⟨scale * a / b, .zero, 0⟩

def direct (r : ℕ → ℕ) (i : ℕ) : Price :=
  ⟨if i < slots then r i else 0, ⟨scale * radix ^ i, 0, scale⟩, 0⟩

def inverse (r : ℕ → ℕ) (i : ℕ) : Price :=
  ⟨if i < slots then scale * scale / r i else 0, ⟨0, scale * radix ^ i, scale⟩, 0⟩

def mul (a b : Price) : Price :=
  ⟨a.ref * b.ref / scale, a.terms.add b.terms, a.fee + b.fee⟩

def add (a b : Price) : Price :=
  if a.ref == 0 || b.ref == 0 || denom ≤ max a.terms.bound b.terms.bound then ⟨0, .zero, 0⟩ else
    ⟨a.ref + b.ref, combine a.ref b.ref a.terms b.terms, max a.fee b.fee + allowance⟩

/-- A zero reference marks an unusable computation. It propagates through
all gates and contributes no inequality at the root. -/
def Valid (x : ℕ → ℝ) (a : Price) (u : ℝ) : Prop :=
  0 < u ∧ (0 < a.ref → ∃ z, Meaning x a.terms z ∧ z - a.fee ≤
    scale * (Real.log u - Real.log (a.ref / (scale : ℝ))))

lemma scale_pos : (0 : ℝ) < scale := by norm_num [scale]

variable {a b : Price} {u v : ℝ}

lemma Valid.mono (ha : Valid x a u) (h : u ≤ v) : Valid x a v := by
  refine ⟨ha.1.trans_le h, ?_⟩
  intro h'
  obtain ⟨z, k, d⟩ := ha.2 h'
  refine ⟨z, k, d.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Real.log_le_log ha.1 h) le_rfl)
    scale_pos.le

private lemma floor_div (m n : ℕ) (hn : 0 < n) :
    (↑(m / n) : ℝ) ≤ m / (n : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by
    exact_mod_cast Nat.div_mul_le_self m n)

lemma valid_fixed (x : ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Valid x (fixed m n) ((m : ℝ) / n) := by
  have hs := scale_pos
  refine ⟨by positivity, ?_⟩
  simp only [fixed, Nat.cast_zero, sub_zero]
  intro h
  refine ⟨0, Columns.value_zero, ?_⟩
  apply mul_nonneg hs.le
  apply sub_nonneg.mpr
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hs]
  refine (floor_div _ _ hn).trans_eq ?_
  rw [Nat.cast_mul]
  ring

lemma valid_direct {r : ℕ → ℕ} {i : ℕ} (hu : 0 < u)
    (he : x i = Real.log u - Real.log (r i / (scale : ℝ))) :
    Valid x (direct r i) u := by
  refine ⟨hu, ?_⟩
  simp only [direct, Nat.cast_zero, sub_zero]
  split
  next hi => exact fun _ => ⟨_, Columns.value_item hi scale, by rw [he]⟩
  · simp

lemma valid_inverse {r : ℕ → ℕ} {i : ℕ} (hu : 0 < u) (hr : 0 < r i)
    (he : x i = Real.log u - Real.log (r i / (scale : ℝ))) :
    Valid x (inverse r i) u⁻¹ := by
  have hs := scale_pos
  refine ⟨inv_pos.mpr hu, ?_⟩
  simp only [inverse, Nat.cast_zero, sub_zero]
  by_cases hidx : i < slots
  case neg => simp [hidx]
  rw [ite_eq_left hidx]
  intro h
  refine ⟨_, (Columns.value_item (radix := radix) (x := x) hidx scale).neg, ?_⟩
  have hl : (↑(scale * scale / r i) : ℝ) / scale ≤ (r i / (scale : ℝ))⁻¹ := by
    rw [div_le_iff₀ hs]
    refine (floor_div _ _ hr).trans_eq ?_
    rw [Nat.cast_mul, inv_div]
    ring
  have l := Real.log_le_log (by positivity) hl
  rw [Real.log_inv] at l
  rw [he, Real.log_inv, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [l]) hs.le

lemma Valid.mul (ha : Valid x a u) (hb : Valid x b v) : Valid x (mul a b) (u * v) := by
  have hs := scale_pos
  refine ⟨mul_pos ha.1 hb.1, ?_⟩
  simp only [Price.mul, Nat.cast_add]
  intro hr
  have ha' : 0 < a.ref := Nat.pos_of_ne_zero (by intro h; simp [h] at hr)
  have hb' : 0 < b.ref := Nat.pos_of_ne_zero (by intro h; simp [h] at hr)
  obtain ⟨g, hg, eg⟩ := ha.2 ha'
  obtain ⟨k, hk, ek⟩ := hb.2 hb'
  refine ⟨_, hg.add hk, ?_⟩
  have h : (↑(a.ref * b.ref / scale) : ℝ) / scale ≤ a.ref / (scale : ℝ) *
    (b.ref / (scale : ℝ)) := by
    refine (div_le_div_of_nonneg_right (floor_div _ _ (show 0 < scale by decide)) hs.le).trans_eq ?_
    rw [Nat.cast_mul]
    ring
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  rw [Real.log_mul ha.1.ne' hb.1.ne']
  linarith only [eg, ek, mul_le_mul_of_nonneg_left hlog hs.le]

private lemma support {a s t u : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) :
    a * (Real.log u - Real.log (a / s) - Real.log t) ≤ s * u / t - a := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < u / (a / s) / t)
  rw [Real.log_div (by positivity) ht.ne', Real.log_div hu.ne' (by positivity)] at h
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  field_simp

private lemma tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    a * (Real.log u - Real.log (a / scale)) + b * (Real.log v - Real.log (b / scale)) ≤
    (a + b) * (Real.log (u + v) - Real.log ((a + b) / scale)) := by
  have hs := scale_pos
  let t := (u + v) / ((a + b) / scale)
  have ht : 0 < t := by unfold t; positivity
  have he : scale * u / t + scale * v / t = a + b := by
    unfold t
    field_simp
  rw [← Real.log_div (add_pos hu hv).ne' (by positivity)]
  change _ ≤ (a + b) * Real.log t
  linarith only [he, support ha hs ht hu, support hb hs ht hv]

include hx in
lemma Valid.add (ha : Valid x a u) (hb : Valid x b v) : Valid x (add a b) (u + v) := by
  refine ⟨add_pos ha.1 hb.1, ?_⟩
  unfold Price.add
  split
  · simp
  next h =>
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at h
    have ha' := Nat.pos_of_ne_zero h.1.1
    have hb' := Nat.pos_of_ne_zero h.1.2
    obtain ⟨g, hg, eg⟩ := ha.2 ha'
    obtain ⟨k, hk, ek⟩ := hb.2 hb'
    obtain ⟨z, hz, d⟩ := hg.combine hx hk h.2 (Nat.add_pos_left ha' b.ref)
    intro _
    refine ⟨z, hz, ?_⟩
    have h₁ : (a.ref : ℝ) * (g - (max a.fee b.fee : ℕ)) ≤
        a.ref * (scale * (Real.log u - Real.log (a.ref / (scale : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sub_le_sub_left (Nat.cast_le.mpr (le_max_left _ _)) _).trans eg
    have h₂ : (b.ref : ℝ) * (k - (max a.fee b.fee : ℕ)) ≤
        b.ref * (scale * (Real.log v - Real.log (b.ref / (scale : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sub_le_sub_left (Nat.cast_le.mpr (le_max_right _ _)) _).trans ek
    have t := tangent (by positivity : 0 < (a.ref : ℝ)) (by positivity : 0 < (b.ref : ℝ)) ha.1 hb.1
    rw [Nat.cast_add, Nat.cast_add]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (a.ref : ℝ) + b.ref)
    linarith only [d, h₁, h₂, mul_le_mul_of_nonneg_left t scale_pos.le]

end Price

/-- Each paid comparison bounds credit plus the log terms by debit. -/
structure Bill where
  credit : ℕ
  debit : ℕ
  terms : Columns

namespace Bill

def zero : Bill := ⟨0, 0, Columns.zero⟩

def pay (n : ℕ) (p : Price) : Bill :=
  if p.ref == 0 then zero else
    ⟨n * scale, n * (p.fee + scale * scale / p.ref + 1), Columns.times n p.terms⟩

def plus (p q : Bill) : Bill :=
  ⟨p.credit + q.credit, p.debit + q.debit, p.terms.add q.terms⟩

def wins (p : Bill) : Bool :=
  p.terms.bound < radix && p.debit + radius * residue p.terms < p.credit

def Sound (x : ℕ → ℝ) (p : Bill) : Prop :=
  ∃ z, Meaning x p.terms z ∧ p.credit + z ≤ (p.debit : ℝ)

lemma sound_zero : Sound x zero := ⟨0, Columns.value_zero, by simp [zero]⟩

lemma Sound.plus {p q : Bill} (h : Sound x p) (g : Sound x q) : Sound x (plus p q) := by
  obtain ⟨z, hz, d⟩ := h
  obtain ⟨w, hw, e⟩ := g
  refine ⟨_, hz.add hw, ?_⟩
  simp only [Bill.plus, Nat.cast_add]
  linarith

lemma sound_pay (n : ℕ) {p : Price} {u : ℝ} (h : Price.Valid x p u) (hu : u ≤ 1) :
    Sound x (pay n p) := by
  have hs := Price.scale_pos
  unfold pay
  split
  · exact sound_zero
  next he =>
    have hr := Nat.pos_of_ne_zero (show p.ref ≠ 0 by simpa using he)
    have hr' : (0 : ℝ) < p.ref := by exact_mod_cast hr
    have hu' := Real.log_nonpos h.1.le hu
    have e := Real.log_le_sub_one_of_pos
      (by positivity : 0 < ((p.ref : ℝ) / scale)⁻¹)
    rw [Real.log_inv, inv_div] at e
    have d : (scale : ℝ) * scale / p.ref < (↑(scale * scale / p.ref) : ℝ) + 1 := by
      rw [div_lt_iff₀ hr', mul_comm _ (p.ref : ℝ)]
      exact_mod_cast Nat.lt_mul_div_succ (scale * scale) hr
    rw [mul_div_assoc] at d
    obtain ⟨z, hz, ez⟩ := h.2 hr
    have b : (scale : ℝ) + z ≤ p.fee + (↑(scale * scale / p.ref) : ℝ) + 1 := by
      linarith only [ez, mul_nonpos_of_nonneg_of_nonpos hs.le hu',
        mul_le_mul_of_nonneg_left e hs.le, d]
    refine ⟨_, hz.times n, ?_⟩
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left b (by positivity)

include hx in
theorem Sound.no_win {p : Bill} (h : Sound x p) (hw : p.wins = true) : False := by
  have he : p.terms.bound < radix ∧ p.debit + radius * residue p.terms < p.credit := by
    simpa [wins] using hw
  have hc : (p.debit : ℝ) + radius * residue p.terms < p.credit := by exact_mod_cast he.2
  obtain ⟨z, hz, h⟩ := h
  linarith only [h, hc, hz.residue_bound hx he.1]

end Bill
end Shannon.Tangent
