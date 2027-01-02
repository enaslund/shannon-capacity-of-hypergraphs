module

public import Shannon.Certificate.Data
public import Shannon.Growth
public import Shannon.Hand

/-! # Lower bounds for the cyclic sunflower hypergraph -/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology
open scoped NNReal

/-- The strict lower bound from the integer certificate. -/
theorem cyclic3_record : (1902864213689987 : ℝ) / 10^15 < capacity Cyclic3 :=
  lt_trans (by norm_num [Certificate.target]) Certificate.verified

/-- Combining the two equal sign frequencies sharpens the same certificate. -/
theorem cyclic3_sharpened : (1902864213691959 : ℝ) / 10^15 < capacity Cyclic3 :=
  Certificate.verified

/-- The supremum is also the limiting rate of the largest codes. -/
theorem cyclic3_growth :
    Tendsto (fun n : ℕ => (alpha Cyclic3 n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity Cyclic3)) :=
  alpha_growth (fun _ => .inl ⟨rfl,rfl⟩)

/-- Codes beating the stated bound in every sufficiently large dimension. -/
theorem large_cyclic3_codes :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → Fin 3),
      IsCode Cyclic3 w ∧ ((1902864213689987 : ℝ) / 10^15)^n < Fintype.card ι :=
  eventually_large_codes (by norm_num) cyclic3_record

/-- The length-two code is 02, 11, 20. -/
theorem cyclic3_short_code : IsCode Cyclic3 (fun i : Fin 3 => ![i,2-i]) :=
  short_code

/-- The elementary rate. -/
theorem cyclic3_sqrt : Real.sqrt 3 ≤ capacity Cyclic3 :=
  sqrt_bound

/-- The three-arm construction with two label coordinates. -/
theorem cyclic3_cube_root : (6 : ℝ) ^ (1/3 : ℝ) ≤ capacity Cyclic3 :=
  cube_root_bound

/-- The explicit radical and its strict decimal estimate. -/
theorem cyclic3_radical :
    1.8663267 < (9 + 18 * Real.sqrt (2 + Real.sqrt 2)) ^ (1/6 : ℝ) ∧
    (9 + 18 * Real.sqrt (2 + Real.sqrt 2)) ^ (1/6 : ℝ) ≤ capacity Cyclic3 :=
  Family.radical

/-- All three translates have fifteen distinct words. -/
theorem cyclic3_family_card (a : Fin 3) : (Family.family a).card = 15 :=
  Family.card a

/-- The list of readings inside the untranslated family is exact. -/
theorem cyclic3_family_triples (i j k : Family.Cell) :
    (∀ l, Cyclic3 (Family.word i l) (Family.word j l) (Family.word k l)) ↔
    Family.weak i j k = true :=
  Family.internal i j k

/-- Every transversal has a coordinate that is not weak. -/
theorem cyclic3_no_transversal :
    ∀ x ∈ Family.family 0, ∀ y ∈ Family.family 1, ∀ z ∈ Family.family 2,
      ¬ ∀ l, Cyclic3 (x l) (y l) (z l) :=
  Family.no_transversal

/-- A simultaneous valuation exact at any specified weighted alphabet.
Its prices are normalized, positively homogeneous, monotone and convex. -/
theorem valuation_lemma (G : Weighted) :
    ∃ V : Valuation, V.val G = G.capacity ∧
      (∀ r : ℝ≥0, V.val (Weighted.atom r) = r) ∧
      ∀ (ι : Type) [Fintype ι] (M : Model ι),
        (∀ (w : ι → ℝ) (a : ℝ), 0 ≤ a → M.price V (fun i => a * w i) = a * M.price V w) ∧
        ∀ (w u v : ι → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
          (∀ i, w i ≤ a * u i + b * v i) → M.price V w ≤ a * M.price V u + b * M.price V v := by
  obtain ⟨V,hV⟩ := valuation_exists G
  exact ⟨V,hV,V.atom,fun _ _ M => ⟨fun w _ ha => M.scale V w ha,
    fun _ _ _ _ _ ha hb h => M.mix V ha hb h⟩⟩

/-- Three equal arms together with their center cost exactly a + b. -/
theorem three_arm_identity (V : Valuation) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    V.three a b = a + b :=
  V.three_identity ha hb

/-- Both endpoint slopes are right derivatives. Their product is at least one half. -/
theorem slope_inequality (V : Valuation) :
    HasDerivWithinAt (V.B 1) V.lam (Set.Ioi 0) 0 ∧
    HasDerivWithinAt (fun t => V.F t 1) V.sig (Set.Ioi 0) 0 ∧
    V.lam ∈ Set.Icc (1/2) 1 ∧ V.sig ∈ Set.Icc (1/2) 1 ∧ 1/2 ≤ V.lam * V.sig :=
  ⟨V.B_deriv,V.F_deriv,V.lam_bounds,V.sig_bounds,V.slope_product⟩

/-- The binary face and three supporting forms of the signed price. -/
theorem arm_support (V : Valuation) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    V.B a b = V.A a b 0 ∧ a + V.lam*b ≤ V.A a b c ∧ a + V.lam*c ≤ V.A a b c ∧
    V.sig*a + (b+c)/2 ≤ V.A a b c := by
  refine ⟨V.binary_face a b, (V.lam_support ha hb).trans (V.B_le_A _ _ _), ?_, ?_⟩
  · rw [V.A_swap]
    exact (V.lam_support ha hc).trans (V.B_le_A _ _ _)
  · rw [add_comm]
    exact (V.sig_support ha (by positivity)).trans (V.average _ _ _)

/-- The two uses of the square, including the nested signed price. -/
theorem cyclic3_square_bounds (V : Valuation) :
    3 * V.p ≤ V.t^2 ∧ 3 * V.F 1 (V.F 1 2) ≤ V.t^4 ∧ 36 ≤ V.t^6 :=
  ⟨V.tag_bound,V.fourth_power,V.sixth_power⟩

/-- The price of the translated family with one and two label coordinates. -/
theorem cyclic3_family_prices (V : Valuation) :
    Family.model.unit V * V.p ≤ V.t^4 ∧ 3 + 6 * V.F 1 1 ≤ Family.model.unit V * V.p^2 ∧
    2 + Real.sqrt 2 ≤ V.F 1 1 ^ 2 :=
  ⟨Family.reuse V,Family.hand_ineq V,V.signed_floor⟩

/-- The comparison with a single binary coordinate. -/
theorem cyclic3_one_bit (V : Valuation) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : V.B d e ≤ 1) :
    3 * V.F d (V.B (2*d*V.B 1 1 + e) (e*V.F 1 2)) ≤ V.t^4 :=
  Parity.one_bit hd he hw

/-- A common invariant allows arbitrary mixtures of the ordinary and limiting updates. -/
theorem cyclic3_recursion (V : Valuation) :
    ∃ S : ℝ → ℝ → ℝ → Prop, S 1 (2 * V.B 1 1) (V.F 1 2) ∧
      ∀ δ y z, S δ y z →
        3 * V.F δ y ≤ V.t^4 ∧
        (∀ d e, 0 ≤ d → 0 ≤ e → V.B d e ≤ 1 →
          S (d*δ) (V.B (d*y+e*δ) (e*z)) (V.B (d*z) (e*y))) ∧
        ∀ d, 0 < d → d ≤ 1 →
          let v := (1-d^2)/2
          S (d*δ) ((1-v)*y + v*z + v*δ/V.lam) ((1-v)*z + v*y + (1-d)^2*δ/(2*V.lam)) :=
  ⟨Parity.State V,Parity.State.initial V,fun _ _ _ h =>
    ⟨h.bound,fun _ _ hd he hw => h.step hd he hw,fun _ hd he => h.flow hd he⟩⟩

end Shannon
