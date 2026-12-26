module

public import Shannon.Six

@[expose] public section

/-!
# The scalar capset bootstrap and the unequal input

This is the six-place version of the capset argument. The hypotheses list
the valuation laws and quotient estimates still needed from the geometry.
In particular, the rank hypothesis uses the four-row return with the
point fraction 0.5833, and the one-exception estimate at length 172.
The proof deduces the numerical interval and an admissible asymmetric
pair of weights without using the two additional mixed lengths.
-/

noncomputable section

open Set

namespace Shannon.Six

/-- The two lower estimates at the endpoint, with the same positive slope. -/
structure Endpoint (l : ℝ) (S : ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ → ℝ) : Prop where
  pos : 0 < l
  sun : ∀ a b, 0 ≤ a → 0 ≤ b → b + l*a ≤ S a b
  signed : ∀ a b, 0 ≤ a → 0 ≤ b → a/(2*l) + b ≤ A a b b

/-- The hypotheses on the projected flags and the two unequal marked
parts are kept separate from the scalar comparisons derived below. -/
structure CapsetInput (Γ u z : ℝ) (S : ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ → ℝ) : Prop where
  ordinary : 192 ≤ u
  arm : z = S u (64 + u/2)
  sunflower : 1.5833 ≤ S 1 1
  zero : S 0 1 = 1
  two : S 2 1 ≤ Γ
  retain : ∀ a b, 0 ≤ a → 0 ≤ b → a ≤ S a b
  scale : ∀ a b, 0 ≤ a → 0 < b → S a b = b * S (a/b) 1
  monotone : ∀ a, 0 ≤ a → MonotoneOn (S a) (Ici 0)
  first : ConvexOn ℝ (Ici 0) (fun x ↦ S x 1)
  second : ∀ a, 0 ≤ a → ConvexOn ℝ (Ici 0) (S a)
  relax : ∀ x y a b, 0 ≤ x → 0 ≤ y → x ≤ a → y ≤ b → A 12 x y ≤ A 12 a b
  swap : ∀ a b, 0 ≤ a → 0 ≤ b → A 12 b a = A 12 a b
  convex : ∀ a b c d r t, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    0 ≤ r → 0 ≤ t → r+t=1 →
    A 12 (r*a+t*c) (r*b+t*d) ≤ r * A 12 a b + t * A 12 c d
  endpoint : ∃ l, Endpoint l S A
  marked : ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧
    (u-192)/4 ≤ a - (64 + u/2) ∧ 2 * (64 + u/2) ≤ a+b ∧
    A 12 (S u a) (S u b) ≤ Γ^7
  projection : ∃ g : ℝ, 0 ≤ g ∧
    (let M := A 12 (24 + 12*0.5833) (24 + 12*0.5833)
     let R := 36*M + 8*S 4 (S 2 (S 1 g))
     A 96 R R / 4096 ≤ g) ∧
    Γ/3 * S (7*172*g/128) 1 ≤ ((u-64)/128)^172

namespace CapsetInput

variable {Γ u z : ℝ} {S : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ}
variable (C : CapsetInput Γ u z S A)

include C

/-- Interpolate between a pair and its reversal. If the second coordinate
already exceeds the target for the first, no mixing is needed. -/
theorem interpolate {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x) (hx' : x ≤ a)
    (hs : x + y ≤ a + b) (hA : A 12 a b ≤ Γ^7) : A 12 x y ≤ Γ^7 := by
  by_cases hxb : x ≤ b
  · exact (C.relax x y a b hx hy hx' (hxy.trans hxb)).trans hA
  have hbx := lt_of_not_ge hxb
  have hab := sub_pos.mpr (hbx.trans_le hx')
  let r := (x-b)/(a-b)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hbx.le) hab.le
  have hr' : r ≤ 1 := (div_le_one hab).mpr (by linarith)
  have he : r * (a-b) = x-b := div_mul_cancel₀ _ hab.ne'
  have h₁ : r*a + (1-r)*b = x := by linarith
  have h₂ : y ≤ r*b + (1-r)*a := by linarith
  have hc := C.convex a b b a r (1-r) ha hb hb ha hr (sub_nonneg.mpr hr') (by ring)
  rw [C.swap a b ha hb, h₁] at hc
  refine (C.relax _ _ _ _ hx hy le_rfl h₂).trans (hc.trans ?_)
  linarith

theorem arm_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 2 * (64 + u/2) ≤ a+b) : 2*z ≤ S u a + S u b := by
  have hu : 0 ≤ u := by linarith [C.ordinary]
  have hmid := (C.second u hu).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hm := C.monotone u hu (mem_Ici.mpr (show 0 ≤ 64 + u/2 by linarith))
    (mem_Ici.mpr (show 0 ≤ 1/2*a+1/2*b by linarith)) (by linarith)
  rw [C.arm]
  linarith

/-- Symmetrization is available before using any preliminary capacity bound. -/
theorem symmetric : A 12 z z ≤ Γ^7 := by
  obtain ⟨a, b, ha, hb, h₁, h₂, h₃⟩ := C.marked
  have hu : 0 ≤ u := by linarith [C.ordinary]
  have hm : 0 ≤ 64 + u/2 := by linarith
  have hz := hu.trans ((C.retain u _ hu hm).trans_eq C.arm.symm)
  have hza := C.monotone u hu (mem_Ici.mpr hm) (mem_Ici.mpr ha) (by linarith [C.ordinary])
  exact C.interpolate (hu.trans (C.retain u a hu ha)) (hu.trans (C.retain u b hu hb))
    hz hz le_rfl (C.arm.trans_le hza) (by linarith [C.arm_mass ha hb h₂]) h₃

/-- Extrapolate the secant from zero to one in the first argument. -/
theorem arm_lower : 64 + 1.0833*u ≤ z := by
  let m := 64 + u/2
  have hu : 0 ≤ u := by linarith [C.ordinary]
  have hm : 0 < m := by dsimp [m]; linarith
  have hr : 1 ≤ u/m := (one_le_div hm).mpr (by dsimp [m]; linarith [C.ordinary])
  have hr' : 0 < u/m := zero_lt_one.trans_le hr
  have sec := C.first.secant_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one)
    (mem_Ici.mpr hr'.le) one_ne_zero hr'.ne' hr
  simp only [C.zero,sub_zero,div_one] at sec
  have h := (le_div_iff₀ hr').mp sec
  have h' := mul_le_mul_of_nonneg_right
    (show 0.5833 ≤ S 1 1 - 1 by linarith [C.sunflower]) hr'.le
  rw [C.arm,C.scale u m hu hm]
  have eq : m * (u/m) = u := mul_div_cancel₀ _ hm.ne'
  have hfinal := mul_le_mul_of_nonneg_left (h'.trans h) hm.le
  change 64 + 1.0833*u ≤ m * S (u/m) 1
  linarith [show m = 64 + u/2 from rfl]

/-- After bounding the ordered return by its doubled letter and taking
the endpoint supporting line twice, only this rational function remains. -/
private def eta (L : ℝ) : ℝ :=
  7 / 4096 * ((36 * (24 + 12*0.5833 + 6/L) + 32) / 8 + 6/L)

private theorem flag_bound {l L g : ℝ} (E : Endpoint l S A) (hl : l ≤ L)
    (hg : 0 ≤ g)
    (ret : let M := A 12 (24 + 12*0.5833) (24 + 12*0.5833)
           let R := 36*M + 8*S 4 (S 2 (S 1 g))
           A 96 R R / 4096 ≤ g) :
    eta L ≤ 7*g/8 := by
  have h₁ := C.retain 1 g zero_le_one hg
  have h₂ := C.retain 2 (S 1 g) (by norm_num) (by linarith)
  have h₄ := C.retain 4 (S 2 (S 1 g)) (by norm_num) (by linarith)
  let M := A 12 (24 + 12*0.5833) (24 + 12*0.5833)
  let R := 36*M + 8*S 4 (S 2 (S 1 g))
  have e₁ : 12 / (2*l) = 6/l := by ring
  have e₂ : 96 / (2*l) = 8*(6/l) := by ring
  have h₆ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6) E.pos hl
  have h₀ : 0 ≤ 6/l := div_nonneg (by norm_num) E.pos.le
  have hM : 12/(2*l) + (24 + 12*0.5833) ≤ M :=
    E.signed _ _ (by norm_num) (by norm_num)
  have hR : 0 ≤ R := by unfold R; linarith
  have h₇ := E.signed 96 R (by norm_num) hR
  change A 96 R R / 4096 ≤ g at ret
  unfold eta
  linarith only [h₄, hM, e₁, e₂, h₆, h₇, ret, show R = 36*M + 8*S 4 (S 2 (S 1 g)) from rfl]

private theorem ordinary_power (lo : 2.242 < Γ) {l L : ℝ} (E : Endpoint l S A)
    (hl : l ≤ L) :
    2.242 * 172 * eta L / 48 ≤ ((u-64)/128)^172 := by
  obtain ⟨g,hg,ret,layer⟩ := C.projection
  have heta := C.flag_bound E hl hg ret
  have hn : 0 ≤ 7*172*g/128 := by positivity
  have h := C.retain _ 1 hn zero_le_one
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ Γ/3 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right
    (show (2.242:ℝ)/3 ≤ Γ/3 by linarith) hn
  exact le_trans (by linarith only [heta]) (h₂.trans (h₁.trans layer))

omit C in
private theorem coarse_gain :
    ((192.74 - 64)/128 : ℝ)^172 < 2.242 * 172 * eta ((2.2422-1)/2) / 48 := by
  norm_num [eta]

omit C in
private theorem fine_gain :
    ((192.7503 - 64)/128 : ℝ)^172 < 2.242 * 172 * eta 0.594 / 48 := by
  norm_num [eta]

private theorem slope_upper (lo : 2.242 < Γ) (hi : Γ ≤ 2.2422)
    {l : ℝ} (E : Endpoint l S A) : l < 0.594 := by
  have hu : 0 < u := by linarith [C.ordinary]
  have hL : l ≤ (2.2422-1)/2 := by
    linarith [E.sun 2 1 (by norm_num) zero_le_one, C.two]
  have hcoarse := lt_of_pow_lt_pow_left₀ 172 (show 0 ≤ (u-64)/128 by linarith [C.ordinary])
    (coarse_gain.trans_le (C.ordinary_power lo E hL))
  have h₀ : 192.74 < u := by linarith
  have hz : 0 ≤ z := by linarith [C.arm_lower]
  have hΓ := pow_le_pow_left₀ (show 0 ≤ Γ by linarith) hi 7
  have ht := (E.signed 12 z (by norm_num) hz).trans (C.symmetric.trans hΓ)
  have hz' := E.sun u (64 + u/2) hu.le (by linarith)
  rw [← C.arm] at hz'
  by_contra! hb
  have ha : 64 + 192.74/2 + l*192.74 ≤ z := by
    linarith [mul_le_mul_of_nonneg_left h₀.le E.pos.le]
  have hrec : 6/(0.594:ℝ) - 18*(l-0.594) ≤ 12/(2*l) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith only [sq_nonneg (l-0.594),hb]
  linarith only [ha,ht,hrec,hb]

theorem ordinary_lower (lo : 2.242 < Γ) (hi : Γ ≤ 2.2422) : 192.7503 ≤ u := by
  obtain ⟨l,E⟩ := C.endpoint
  have hl := C.slope_upper lo hi E
  have h := lt_of_pow_lt_pow_left₀ 172 (show 0 ≤ (u-64)/128 by linarith [C.ordinary])
    (fine_gain.trans_le (C.ordinary_power lo E hl.le))
  linarith

theorem arm_upper (lo : 2.242 < Γ) (hi : Γ ≤ 2.2422) : z ≤ 274.82 := by
  obtain ⟨l,E⟩ := C.endpoint
  have hl := C.slope_upper lo hi E
  have hz : 0 ≤ z := by linarith [C.ordinary,C.arm_lower]
  have hΓ := pow_le_pow_left₀ (show 0 ≤ Γ by linarith) hi 7
  have ht := (E.signed 12 z (by norm_num) hz).trans (C.symmetric.trans hΓ)
  have hn := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 12 by norm_num)
    (show 0 < 2*l by linarith [E.pos]) (show 2*l ≤ 2*0.594 by linarith)
  linarith only [ht,hn]

/-- Extend the secant from u/2 to 64+u/2 to the larger marked weight.
This uses convexity of the second argument only on nonnegative inputs. -/
private theorem displaced_arm (hi : Γ ≤ 2.2422) (hu : 192.7503 ≤ u) (hu' : u ≤ 194.61)
    {a : ℝ} (ha : (u-192)/4 ≤ a - (64 + u/2)) :
    z * (1 + shift u) ≤ S u a := by
  have hu₀ : 0 < u := by linarith
  have hz := C.arm_lower
  have hz₀ : 0 < z := by linarith
  have hlu : S u (u/2) ≤ 2.2422*u/2 := by
    rw [C.scale u (u/2) hu₀.le (by linarith), show u/(u/2) = 2 by field_simp]
    linarith only [mul_le_mul_of_nonneg_left (C.two.trans hi) hu₀.le]
  have hm : 0 ≤ 64 + u/2 := by linarith
  have hsec := (C.second u hu₀.le).secant_mono
    (mem_Ici.mpr (show 0 ≤ u/2 by linarith)) (mem_Ici.mpr hm)
    (mem_Ici.mpr (show 0 ≤ a by linarith)) (by linarith) (by linarith) (by linarith)
  rw [← C.arm, show 64+u/2-u/2 = 64 by ring, le_div_iff₀ (by linarith)] at hsec
  have hfac : 0 ≤ z - 2.2422*u/2 := by linarith
  calc
    z * (1 + shift u) ≤ z * (1 + (u-192)/256 * (1 - 2.2422*u/(2*z))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (shift_le_secant hu hu' hz) _) hz₀.le
    _ = z + ((z-2.2422*u/2)/64) * ((u-192)/4) := by field_simp; ring
    _ ≤ z + ((z-2.2422*u/2)/64) * (a-(64+u/2)) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left ha (by positivity)) _
    _ ≤ z + ((z-S u (u/2))/64) * (a-(64+u/2)) := by
      have hn : 0 ≤ a - (64+u/2) := by linarith
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hn) _
    _ ≤ S u a := by linarith only [hsec]

/-- Numerically bounded weights and a uniform asymmetric signed input. -/
theorem bootstrap (lo : 2.242 < Γ) (hi : Γ ≤ 2.2422) :
    192.7503 ≤ u ∧ u ≤ 194.61 ∧ 0 < z ∧ z ≤ 274.82 ∧ 64 + 1.0833*u ≤ z ∧
    A 12 (z*(1+shift u)) (z*(1-shift u)) ≤ Γ^7 := by
  have hu := C.ordinary_lower lo hi
  have hw := C.arm_lower
  have hz := C.arm_upper lo hi
  have hu' : u ≤ 194.61 := by linarith
  have hz₀ : 0 < z := by linarith
  refine ⟨hu,hu',hz₀,hz,hw,?_⟩
  obtain ⟨a,b,ha,hb,h₁,h₂,h₃⟩ := C.marked
  have hu₀ : 0 ≤ u := by linarith
  obtain ⟨ht,ht'⟩ := shift_range hu hu'
  refine C.interpolate (hu₀.trans (C.retain _ _ hu₀ ha)) (hu₀.trans (C.retain _ _ hu₀ hb))
    (mul_nonneg hz₀.le (by linarith)) (mul_nonneg hz₀.le (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hz₀.le) (C.displaced_arm hi hu hu' h₁) ?_ h₃
  linarith only [C.arm_mass ha hb h₂]

end CapsetInput

end Shannon.Six
