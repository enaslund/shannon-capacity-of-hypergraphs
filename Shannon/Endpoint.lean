module

public import Shannon.Capset

@[expose] public section

/-!
# Two inputs to the scalar capset argument

We derive the endpoint estimates from the six-cell quotient using only
secants of convex functions. No differentiability assumption on either
valuation is necessary. The final part uses subadditivity of the ternary
valuation to turn a six-and-two split into the marked weight estimates.
-/

noncomputable section

open Set

namespace Shannon.Six

/-- The ordinary valuation laws used in the endpoint proof, together
with the quotient in the product of an ordered and a signed factor. -/
structure EndpointLaws (S : ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ → ℝ) : Prop where
  sun_unit : ∀ t, 0 ≤ t → 1 ≤ S t 1
  sun_single : ∀ a, 0 ≤ a → a ≤ S a 0
  sun_total : S 1 1 ≤ 2
  sun_scale : ∀ a b, 0 ≤ a → 0 < b → S a b = b * S (a/b) 1
  signed_unit : ∀ a, 0 ≤ a → 1 ≤ A a 1 1
  signed_single : ∀ a, 0 ≤ a → a ≤ A a 0 0
  signed_total : A 1 1 1 ≤ 2
  signed_scale : ∀ a b, 0 ≤ a → 0 < b → A a b b = b * A (a/b) 1 1
  signed_convex : ConvexOn ℝ (Ici 0) (fun a ↦ A a 1 1)
  signed_mono : ∀ a b c, 0 ≤ a → 0 ≤ b → b ≤ c → A a b b ≤ A a c c
  average : ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    A a ((b+c)/2) ((b+c)/2) ≤ A a b c
  quotient : ∀ a t, 0 < a → 0 < t →
    A a (S t (1+a*t)) (S t 1) ≤ S t 1 * A a 1 1

namespace EndpointLaws

variable {S : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} (L : EndpointLaws S A)

/-- The endpoint slope is the infimum of all forward secants. -/
def slopes (S : ℝ → ℝ → ℝ) : Set ℝ :=
  {r | ∃ t : ℝ, 0 < t ∧ r = (S t 1 - 1) / t}

def slope (S : ℝ → ℝ → ℝ) : ℝ := sInf (slopes S)

private lemma inhabited (S : ℝ → ℝ → ℝ) : (slopes S).Nonempty :=
  ⟨_, 1, zero_lt_one, rfl⟩

include L

private lemma nonneg : 0 ≤ slope S := by
  refine le_csInf (inhabited S) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact div_nonneg (sub_nonneg.mpr (L.sun_unit _ ht.le)) ht.le

private lemma le_secant {t : ℝ} (ht : 0 < t) : slope S ≤ (S t 1 - 1)/t := by
  apply csInf_le _ (show (S t 1 - 1)/t ∈ slopes S from ⟨t,ht,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact div_nonneg (sub_nonneg.mpr (L.sun_unit _ hu.le)) hu.le

theorem slope_upper : slope S ≤ 1 := by
  have h := L.le_secant (t := 1) zero_lt_one
  rw [div_one] at h
  linarith [L.sun_total]

theorem sun_estimate (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b + slope S * a ≤ S a b := by
  rcases hb.eq_or_lt with he | hb
  · subst b
    linarith [L.sun_single a ha, mul_le_mul_of_nonneg_right L.slope_upper ha]
  rw [L.sun_scale a b ha hb]
  rcases ha.eq_or_lt with he | ha
  · subst a
    simp only [zero_div,mul_zero,add_zero]
    simpa using mul_le_mul_of_nonneg_left (L.sun_unit 0 le_rfl) hb.le
  have h := (le_div_iff₀ (div_pos ha hb)).mp (L.le_secant (div_pos ha hb))
  rw [← mul_div_assoc,div_le_iff₀ hb] at h
  linarith

/-- Set r = 1 + t * (slope + a/2). The mean of the two positive
weights given by the six-cell quotient is at least r. -/
private lemma rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let r := 1 + t * (slope S + a/2)
    r * A (a/r) 1 1 ≤ S t 1 * A a 1 1 := by
  let r := 1 + t * (slope S + a/2)
  have h₁ := L.sun_estimate t (1+a*t) ht.le (by positivity)
  have h₂ := L.sun_estimate t 1 ht.le zero_le_one
  have h₀ := L.nonneg
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ (S t (1+a*t) + S t 1)/2 := by unfold r; linarith
  have hi := L.signed_mono a _ _ ha.le hr.le hs
  rw [L.signed_scale a r ha.le hr] at hi
  have hb : 0 ≤ S t (1+a*t) := by linarith [mul_nonneg h₀ ht.le, mul_pos ha ht]
  have hc : 0 ≤ S t 1 := zero_le_one.trans (L.sun_unit _ ht.le)
  exact hi.trans ((L.average a _ _ ha.le hb hc).trans (L.quotient _ _ ha ht))

/-- For each a < b, let m be the slope of the signed section from a to b.
Convexity bounds the slope from a/r to a by m. This makes a lower bound
on *every* sunflower secant, hence on its infimum. -/
private lemma signed_secant {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    A a 1 1 ≤ (2 * slope S + a) * ((A b 1 1 - A a 1 1)/(b-a)) := by
  let m := (A b 1 1 - A a 1 1)/(b-a)
  let k := slope S + a/2
  have hk : 0 < k := by unfold k; linarith [L.nonneg]
  have hf : 0 < A a 1 1 := zero_lt_one.trans_le (L.signed_unit _ ha.le)
  have lower : k * (A a 1 1 - a*m) / A a 1 1 ≤ slope S := by
    refine le_csInf (inhabited S) ?_
    rintro _ ⟨t, ht, rfl⟩
    let r := 1 + t*k
    have hr : 1 < r := by unfold r; linarith [mul_pos ht hk]
    have hr₀ := zero_lt_one.trans hr
    have haux : a/r < a := by
      rw [div_lt_iff₀ hr₀]
      exact lt_mul_of_one_lt_right ha hr
    have hsec : (A a 1 1 - A (a/r) 1 1)/(a-a/r) ≤ m :=
      L.signed_convex.slope_mono_adjacent (mem_Ici.mpr (div_pos ha hr₀).le)
        (mem_Ici.mpr (ha.trans hab).le) haux hab
    have hstep := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (sub_pos.mpr haux)).mp hsec) hr₀.le
    have he : r * (a/r) = a := mul_div_cancel₀ _ hr₀.ne'
    have hres : r * A (a/r) 1 1 ≤ S t 1 * A a 1 1 := L.rescale ha ht
    have hmid : r * A a 1 1 - m * a * (r-1) ≤ S t 1 * A a 1 1 := by
      linarith only [hstep,hres,congrArg (fun x ↦ m*x) he]
    rw [div_le_div_iff₀ hf ht]
    unfold r at hmid
    linarith only [hmid]
  rw [div_le_iff₀ hf] at lower
  change A a 1 1 ≤ (2 * slope S + a)*m
  apply le_of_mul_le_mul_left _ ha
  unfold k at lower
  linarith only [lower]

/-- Multiplying the secant inequality by b-a and using A(a,1,1) ≥ 1
gives b - 2*l*(A(b,1,1)-1) ≤ a*A(b,1,1) for every a in (0,b).
If the left side were positive, choose a to halve it. -/
theorem signed_section {b : ℝ} (hb : 0 < b) :
    b ≤ 2 * slope S * (A b 1 1 - 1) := by
  let gap := b - 2 * slope S * (A b 1 1 - 1)
  have hF := L.signed_unit b hb.le
  have hF' : 0 < A b 1 1 := zero_lt_one.trans_le hF
  have hgap : gap ≤ b := sub_le_self _ (mul_nonneg
    (mul_nonneg (by norm_num) L.nonneg) (sub_nonneg.mpr hF))
  by_contra! hbad
  have hg : 0 < gap := sub_pos.mpr hbad
  let a := gap / (2 * A b 1 1)
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := by
    rw [show a = gap / (2 * A b 1 1) from rfl, div_lt_iff₀ (by positivity)]
    exact hgap.trans_lt (lt_mul_of_one_lt_right hb (by linarith))
  have h₁ := (L.signed_unit a ha.le).trans (L.signed_secant ha hab)
  rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hab)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (L.signed_unit a ha.le)
    (show 0 ≤ 2 * slope S + a by linarith [L.nonneg])
  have he : a*(2 * A b 1 1) = gap := div_mul_cancel₀ _ (by positivity)
  unfold gap at he hg
  linarith only [h₁,h₂,he,hg]

theorem slope_lower : 1/2 ≤ slope S := by
  have h := L.signed_section (b := 1) zero_lt_one
  linarith [mul_le_mul_of_nonneg_left L.signed_total L.nonneg]

theorem signed_estimate (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a/(2 * slope S) + b ≤ A a b b := by
  have hl : 0 < 2 * slope S := by linarith [L.slope_lower]
  rcases hb.eq_or_lt with he | hb
  · subst b
    rw [add_zero]
    exact le_trans ((div_le_iff₀ hl).mpr
      (le_mul_of_one_le_right ha (by linarith [L.slope_lower]))) (L.signed_single _ ha)
  rw [L.signed_scale a b ha hb]
  rcases ha.eq_or_lt with he | ha
  · subst a
    simp only [zero_div,zero_add]
    simpa using mul_le_mul_of_nonneg_left (L.signed_unit 0 le_rfl) hb.le
  have h := (div_le_iff₀ hb).mp (L.signed_section (div_pos ha hb))
  rw [← le_sub_iff_add_le, div_le_iff₀ hl]
  linarith only [h]

/-- The common endpoint parameter required by the scalar bootstrap. -/
theorem endpoint : ∃ l, Endpoint l S A :=
  ⟨slope S, by linarith [L.slope_lower], L.sun_estimate, L.signed_estimate⟩

end EndpointLaws

/-- Ternary valuation laws and the direct seven-coordinate quotient.
The two unequal terms are precisely the marked parts of sizes 166 and 162. -/
structure MarkedInput (Γ u : ℝ) (S : ℝ → ℝ → ℝ) (A K : ℝ → ℝ → ℝ → ℝ) : Prop where
  subadd : ∀ a b c d e f, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
    K (a+d) (b+e) (c+f) ≤ K a b c + K d e f
  scale : ∀ a b c r, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ r →
    K (r*a) (r*b) (r*c) = r * K a b c
  binary : ∀ a b, 0 ≤ a → 0 ≤ b → 2*a ≤ K a a b
  binary_only : ∀ a, 0 ≤ a → K a a 0 = 2*a
  ordinary_eq : u = 64 + K 64 64 8
  quotient : A 12 (S u (80 + K 40 40 6)) (S u (120 + K 20 20 2)) ≤ Γ^7

namespace MarkedInput

variable {Γ u : ℝ} {S : ℝ → ℝ → ℝ} {A K : ℝ → ℝ → ℝ → ℝ}
variable (M : MarkedInput Γ u S A K)

include M

theorem ordinary : 192 ≤ u := by
  linarith [M.ordinary_eq,M.binary 64 8 (by norm_num) (by norm_num)]

/-- Complete the larger marked triple to 3/4 of the ordinary triple,
then complete the sum of the two marked triples to the ordinary triple. -/
theorem marked : ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧
    (u-192)/4 ≤ a - (64 + u/2) ∧ 2 * (64 + u/2) ≤ a+b ∧
    A 12 (S u a) (S u b) ≤ Γ^7 := by
  refine ⟨80 + K 40 40 6,120 + K 20 20 2,?_,?_,?_,?_,M.quotient⟩
  · linarith [M.binary 40 6 (by norm_num) (by norm_num)]
  · linarith [M.binary 20 2 (by norm_num) (by norm_num)]
  · have h := M.subadd 40 40 6 8 8 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have h' := M.scale 64 64 8 (3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [M.binary_only 8 (by norm_num)] at h
    norm_num at h h'
    linarith [M.ordinary_eq]
  · have h := M.subadd 40 40 6 20 20 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have h' := M.subadd 60 60 8 4 4 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [M.binary_only 4 (by norm_num)] at h'
    norm_num at h h'
    linarith [M.ordinary_eq]

end MarkedInput

end Shannon.Six
