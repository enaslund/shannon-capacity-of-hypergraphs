module

public import Shannon.ActiveSplit

@[expose] public section

/-!
# Solving the recurrence for a prescribed row

The selector at a vertex inspects only the upper space. Its two inputs
to the reduction are its marginal probability and a guaranteed fraction
of the original mass in expected value. The primary rows and the selector
are drawn independently, but every vertex uses the same draws.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s : Finset β} {w : β → ℝ}
  {V : Global T} {d : ℕ} {p v g : ℝ} {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop}

def Marginal (d : ℕ) (χ : γ → Space E → Prop) (p : ℝ) : Prop :=
  ∀ T : Space E, Module.finrank F T = d + 1 → 𝔼 a, ind (χ a T) = p

def Valued (V : Global T) (d : ℕ) (χ : γ → Space E → Prop) (v : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System d G L s → (∀ i, 0 ≤ w i) →
      v * (∑ i ∈ s, w i) ≤ 𝔼 a, cost V G w (keep L s fun X => χ a X.2)

abbrev Bound (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (V : Global T) (d : ℕ) (v : ℝ) : Prop := Valued (E := E) V d hit v

def LocalValue (V : Global T) (G : Model β) (L : β → Flag E) (s : Finset β)
    (w : β → ℝ) (χ : γ → Space E → Prop) (v : ℝ) : Prop :=
  v * (∑ i ∈ s, w i) ≤ 𝔼 a, cost V G w (keep L s fun X => χ a X.2)

lemma high_average_of (h : System (d + 1) G L s) (hg : ∀ a : Form E,
    LocalValue V G (fun i => cut a (L i)) (keep L s (fun X => hit a X.1)) w hit g) :
    (1 - 1 / 2 ^ (d + 1)) * g * (∑ i ∈ s, w i) ≤ 𝔼 a, 𝔼 b, cost V G w (keep L s (High a b)) := by
  let t (a : Form E) := keep L s (fun X => hit a X.1)
  have mass : 𝔼 a, ∑ i ∈ t a, w i = (1 - 1 / 2 ^ (d + 1)) * (∑ i ∈ s, w i) :=
    mass_mean w L s (fun a X => hit a X.1) (fun _ hi => prob_hit (h.dims hi).2.1)
  rw [mul_comm _ g, mul_assoc, ← mass, Finset.mul_expect]
  refine mean_le fun a => ?_
  refine (hg a).trans (mean_le fun b => cost_mono _ _ _ ?_)
  intro i hi
  obtain ⟨hi, hb⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2, hb⟩

lemma high_average (h : System (d + 1) G L s) (hw : ∀ i, 0 ≤ w i) (hg : Bound E V d g) :
    (1 - 1 / 2 ^ (d + 1)) * g * (∑ i ∈ s, w i) ≤ 𝔼 a, 𝔼 b, cost V G w (keep L s (High a b)) := by
  apply high_average_of h
  intro a
  exact hg (h.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw

omit [Nonempty γ] in
lemma low_average_of (h : System (d + 1) G L s) (hv : ∀ a b : Form E,
    LocalValue V G (fun i => cut b (L i))
      (keep L s (fun X => ¬hit a X.2 ∧ hit b X.1)) w χ v) :
    ((1 / 2 ^ (d + 1)) / 2) * (1 - 1 / 2 ^ (d + 1)) * v * (∑ i ∈ s, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, cost V G w (keep L s (Low a b (χ c))) := by
  let P (a b : Form E) (X : Flag E) := ¬hit a X.2 ∧ hit b X.1
  let t (a b : Form E) := keep L s (P a b)
  have mass : 𝔼 a, 𝔼 b, ∑ i ∈ t a b, w i =
      ((1 / 2 ^ (d + 1)) / 2) * (1 - 1 / 2 ^ (d + 1)) * (∑ i ∈ s, w i) := by
    have eq (a b : Form E) : (∑ i ∈ t a b, w i) = 𝔼 _c : Form E, ∑ i ∈ t a b, w i :=
      (Fintype.expect_const _).symm
    conv_lhs => enter [2, a, 2, b]; rw [eq]
    apply mass_three w L s (fun a b (_ : Form E) => P a b)
    intro i hi
    simp_rw [Fintype.expect_const, P, ind_and]
    rw [← Fintype.expect_mul_expect, prob_miss (h.dims hi).2.2, prob_hit (h.dims hi).2.1]
    rw [pow_succ _ (d + 1), div_mul_eq_div_div]
  rw [mul_comm _ v, mul_assoc, ← mass]
  simp_rw [Finset.mul_expect]
  refine mean_le fun a => mean_le fun b => ?_
  refine (hv a b).trans (mean_le fun c => cost_mono _ _ _ ?_)
  intro i hi
  obtain ⟨hi, hc⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2.1, (kept.mp hi).2.2, hc⟩

omit [Nonempty γ] in
lemma low_average (h : System (d + 1) G L s) (hw : ∀ i, 0 ≤ w i) (hv : Valued V d χ v) :
    ((1 / 2 ^ (d + 1)) / 2) * (1 - 1 / 2 ^ (d + 1)) * v * (∑ i ∈ s, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, cost V G w (keep L s (Low a b (χ c))) := by
  apply low_average_of h
  intro a b
  exact hv (h.after_cut b (subset _ _ _) (fun _ hi => (kept.mp hi).2.2)) hw

lemma arm_average (h : System (d + 1) G L s) (hw : ∀ i, 0 ≤ w i)
    (hg : Bound E V d g) (hv : Valued V d χ v) :
    (∑ i ∈ s, w i) * ((1 - 1 / 2 ^ (d + 1)) * (g + (1 / 2 ^ (d + 1)) * v / 2)) ≤
      𝔼 a, 𝔼 b, 𝔼 c, armPrice V G w L s a b (χ c) := by
  simp_rw [armPrice, Finset.expect_add_distrib, Fintype.expect_const]
  exact le_trans (by ring_nf; exact le_rfl)
    (add_le_add (high_average h hw hg) (low_average h hw hv))

omit [Nonempty γ] in
lemma center_average (h : System (d + 1) G L s) (w : β → ℝ) (R : Prop → Prop)
    (hp : ∀ T : Space E, Module.finrank F T = d + 1 → 𝔼 a, ind (R (χ a T)) = p) :
    𝔼 a, 𝔼 b, 𝔼 c, ∑ i ∈ keep L s (center a b (χ c) R), w i =
      p * (1 / 2 ^ (d + 1)) ^ 2 / 2 * (∑ i ∈ s, w i) := by
  apply mass_three w L s (fun a b c => center a b (χ c) R)
  intro i hi
  simp_rw [center, ind_and, ← Finset.mul_expect, hp _ (h.dims hi).2.1,
    ← Finset.expect_mul, prob_core (h.dims hi)]
  ring

/-- The row reduction needs only the expected price of one arm. -/
lemma reduce_of (hp : Marginal d χ p) (h : System (d + 1) G L s) (hw : ∀ i, 0 ≤ w i)
    (arm : (∑ i ∈ s, w i) * ((1 - 1 / 2 ^ (d + 1)) * (g + (1 / 2 ^ (d + 1)) * v / 2)) ≤
      𝔼 a, 𝔼 b, 𝔼 c, armPrice V G w L s a b (χ c)) :
    let x : ℝ := 1 / 2 ^ (d + 1)
    let t := (1 - x) * (g + x * v / 2)
    LocalValue V G L s w hit (A V (p * x ^ 2 / 2) t t + (1 - p) * x ^ 2 / 2) := by
  intro x t
  unfold LocalValue
  let m := ∑ i ∈ s, w i
  let W (a b : Form E) (c : γ) := weights V G w L s a b (χ c)
  let Q (a b : Form E) (c : γ) := ∑ i ∈ keep L s (center a b (χ c) Not), w i
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => hw i
  have hw' (i : Fin 3) : m * ![p * x ^ 2 / 2, t, t] i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i := by
    fin_cases i
    · exact (mul_comm m (p * x ^ 2 / 2)).trans_le (center_average h w id (χ := χ) hp).ge
    · exact arm
    · rw [Finset.expect_comm]
      exact arm
  have signedMean := three_means V signed W (fun a b c => weights_nonneg _ _ _ _ _ _ _ _ hw)
    (v := fun i => m * ![p * x ^ 2 / 2, t, t] i) hw'
  rw [signed.scale V _ hm] at signedMean
  have hq : (1 - p) * x ^ 2 / 2 * m = 𝔼 a, 𝔼 b, 𝔼 c, Q a b c := by
    refine (center_average h w Not (χ := χ) ?_).symm
    intro T hT
    simp_rw [ind_not, Finset.expect_sub_distrib, Fintype.expect_const, hp T hT]
  rw [add_mul, mul_comm (A _ _ _ _), add_comm, hq]
  refine (add_le_add le_rfl signedMean).trans ?_
  simp_rw [← Finset.expect_add_distrib]
  let C (a : Form E) := cost V G w (keep L s (active a))
  have eq (a : Form E) : (𝔼 b, C (a + b)) = 𝔼 θ, C θ :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  have eq' : (𝔼 a, 𝔼 b, 𝔼 _c : γ, C (a + b)) = 𝔼 θ, C θ := by
    simp_rw [Fintype.expect_const, eq, Fintype.expect_const]
  refine le_trans ?_ eq'.le
  exact mean_le fun a => mean_le fun b => mean_le fun c => value V a b (χ c) h hw

theorem reduce (hg : Bound E V d g) (hp : Marginal d χ p) (hv : Valued V d χ v) :
    let x : ℝ := 1 / 2 ^ (d + 1)
    let t := (1 - x) * (g + x * v / 2)
    Bound E V (d + 1) (A V (p * x ^ 2 / 2) t t + (1 - p) * x ^ 2 / 2) := by
  intro x t β G L s w h hw
  exact reduce_of hp h hw (arm_average h hw hg hv)

end Shannon.Layer.Active

/-!
## Initial values of the row recurrence

At rank zero the flags are nonzero points and each proper edge
sums to zero. A binary linear form cannot take the value one at
all three points. Its nonzero set is therefore independent, and
a uniform form retains half the mass in expectation.

The recurrence `ordinary` applies the same row test at the next rank.
-/

namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]

lemma Dims.bottom {X : Flag E} (h : Dims 0 X) : X.1 = ⊥ :=
  Submodule.finrank_eq_zero.mp h.2.1

lemma Dims.one {X : Flag E} (h : Dims 0 X) : ∃ x ∈ X.2, x ≠ (0 : E) := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro e
  have t := h.2.2
  rw [e, finrank_bot] at t
  contradiction

lemma common_zero {X Y Z : Flag E} (hx : Dims 0 X) (hy : Dims 0 Y)
    (e : Edge X Y Z) :
    ∃ x y z, x + y + z = (0 : E) ∧ X.2 = adjoin ⊥ x ∧
      Y.2 = adjoin ⊥ y ∧ Z.2 = adjoin ⊥ z := by
  rcases e with ⟨T, x, y, z, t, rfl, rfl, rfl⟩ | ⟨T, x, y, z, rfl, rfl, rfl⟩
  · have ht : T = ⊥ := hx.bottom
    exact ⟨x, y, z, t, by rw [← ht], by rw [← ht], by rw [← ht]⟩
  · obtain ⟨v, hv, hv'⟩ := hx.one
    have h : adjoin (adjoin T x) y ≤ ⊥ :=
      adjoin_le (le_of_eq hx.bottom) (le_of_eq hy.bottom (here T y))
    exact (hv' (h hv)).elim

lemma Edge.points {X Y Z : Flag E} (e : Edge X Y Z) (hx : Dims 0 X) (hy : Dims 0 Y)
    {x y z : E} (hm : x ∈ X.2) (hn : y ∈ Y.2) (ho : z ∈ Z.2)
    (h₁ : x ≠ 0) (h₂ : y ≠ 0) (h₃ : z ≠ 0) : x + y + z = 0 := by
  obtain ⟨u, v, t, r, ex, ey, ez⟩ := common_zero hx hy e
  rw [ex] at hm
  rw [ey] at hn
  rw [ez] at ho
  have unique {x y : E} (h : x ∈ adjoin ⊥ y) (hx' : x ≠ 0) : x = y := by
    rcases cases_mem h with m | ⟨a, ha, rfl⟩
    · exact (hx' m).elim
    · rw [show a = 0 from ha, zero_add]
  rw [unique hm h₁, unique hn h₂, unique ho h₃, r]

lemma initial (E : Type) [AddCommGroup E] [Module F E] [Finite E] (V : Global T) :
    Bound E V 0 (1 / 2) := by
  intro β G L s w h hw
  have mass : (𝔼 a, ∑ i ∈ keep L s (active a), w i) = (1 / 2) * (∑ i ∈ s, w i) := by
    apply mass_mean w L s active
    intro i hi
    unfold active
    rw [prob_hit (h.dims hi).2.2]
    norm_num
  rw [← mass]
  refine mean_le fun a => (h.sub (subset _ _ _)).free V hw ?_
  intro i j k hi hj hk e
  obtain ⟨i', hx⟩ := kept.mp hi
  obtain ⟨j', hy⟩ := kept.mp hj
  have hz := (kept.mp hk).2
  obtain ⟨x, y, z, t, ex, ey, ez⟩ := common_zero (h.dims i') (h.dims j') e
  unfold active at hx hy hz
  rw [ex] at hx
  rw [ey] at hy
  rw [ez] at hz
  exact no_common t (fun g => g bot_le) hx hy hz

variable {ι : Type} [Fintype ι] {V : Global T} {q : ℝ}

lemma every_point (ι : Type) [Fintype ι] (hp : PointBound V q) :
    Valued (E := ι → F) (γ := Unit) V 0 (fun _ _ => True) q := by
  intro β G L s w h hw
  have eq : keep L s (fun _ => True) = s := by simp [keep]
  simp only [eq, Fintype.expect_const]
  choose P hm hn using fun i : s => (h.dims i.property).one
  rw [← Finset.sum_coe_sort]
  apply hp (block G s) (fun i => w i.val) P (fun _ => hw _) hn
  intro i j k e
  rcases h.edges i.property j.property k.property e with ⟨a, b⟩ | g | g
  · exact .inl ⟨Subtype.ext a, Subtype.ext b⟩
  · exact .inr (g.points (h.dims i.property) (h.dims j.property)
      (hm i) (hm j) (hm k) (hn i) (hn j) (hn k))
  · right
    rw [add_right_comm]
    exact g.points (h.dims i.property) (h.dims k.property)
      (hm i) (hm k) (hm j) (hn i) (hn k) (hn j)

lemma ordinary {d : ℕ} {g : ℝ} (h : Bound E V d g) :
    let x : ℝ := 1 / 2 ^ (d + 1)
    let t := (1 - x) * (1 + x / 2) * g
    Bound E V (d + 1) (A V ((1 - x) * x ^ 2 / 2) t t + x ^ 3 / 2) := by
  intro x t
  have p : Marginal (E := E) d hit (1 - x) := fun _ hT => prob_hit hT
  have rec' := reduce h p h
  change Bound E V (d + 1) (A V ((1 - x) * x ^ 2 / 2) ((1 - x) *
    (g + x * g / 2)) ((1 - x) * (g + x * g / 2)) +
    (1 - (1 - x)) * x ^ 2 / 2) at rec'
  rw [show (1 - x) * (g + x * g / 2) = t by unfold t; ring,
      show (1 - (1 - x)) * x ^ 2 / 2 = x ^ 3 / 2 by ring] at rec'
  exact rec'

end Shannon.Layer.Active

/-!
## Passing a finite row bound to every larger dimension

The product of survival factors can be avoided. Continue the ordinary
recursion using only the universal signed estimate A(a,t,t) ≥ t+a/2.
The discounted lower bound then persists at every larger dimension.
-/

namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {V : Global T} {d : ℕ} {v η : ℝ}

lemma Valued.unrestricted {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop}
    (h : Valued V d χ v) {β : Type} {G : Model β} {L : β → Flag E} {s : Finset β}
    {w : β → ℝ} (hs : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    v * (∑ i ∈ s, w i) ≤ cost V G w s := by
  apply (h hs hw).trans
  exact le_trans (mean_le fun a => cost_mono V G w
    (subset L s (fun X => χ a X.2))) (Fintype.expect_const _).le

lemma Valued.weaken {γ : Type} [Fintype γ] {χ : γ → Space E → Prop}
    (h : Valued V d χ v) (he : η ≤ v) : Valued V d χ η := by
  intro β G L s w hs hw
  exact (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun i _ => hw i)).trans (h hs hw)

lemma signed_half (V : Global T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b + a / 2 ≤ A V a b b := by
  have L := endpointLaws V
  have hl := L.slope_lower
  rw [add_comm]
  refine le_trans (add_le_add_left ?_ b) (L.signed_estimate _ _ ha hb)
  exact div_le_div_of_nonneg_left ha (by linarith) (by linarith [L.slope_upper])

private lemma extend_eta (V : Global T) {x g : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) (he : η ≤ 1 / 2) (h : η ≤ (1 - x) * g) (hg : 0 ≤ g) :
    let t := (1 - x) * (1 + x / 2) * g
    η ≤ (1 - x / 2) * (A V ((1 - x) * x ^ 2 / 2) t t + x ^ 3 / 2) := by
  intro t
  have hx₁ : 0 ≤ 1 - x := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have hmul : 0 ≤ 1 - x / 2 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add_left (signed_half V (by positivity) ht) (x ^ 3 / 2)) hmul)
  have e : (1 - x / 2) * t = (1 - x ^ 2 / 4) * ((1 - x) * g) := by unfold t; ring
  have c : 0 ≤ 1 - x ^ 2 / 4 := by nlinarith
  have r : 1 / 2 ≤ (1 - x / 2) * (1 - x) := by nlinarith
  have q := mul_le_mul_of_nonneg_right r (sq_nonneg x)
  have u := mul_le_mul_of_nonneg_right he (sq_nonneg x)
  have p := mul_nonneg hmul (show 0 ≤ x ^ 3 by positivity)
  nlinarith only [q, u, p, e, mul_le_mul_of_nonneg_left h c]

theorem persistent (h : Bound E V d v) (hd : 1 ≤ d)
    (he : 0 ≤ η) (he' : η ≤ 1 / 2) (hle : η ≤ (1 - 1 / 2 ^ (d + 1)) * v) (r : ℕ) :
    ∃ g, Bound E V (r + d) g ∧ η ≤ (1 - 1 / 2 ^ (r + d + 1)) * g := by
  induction r with
  | zero => simpa using (show ∃ g, Bound E V d g ∧ η ≤ (1 - 1 / 2 ^ (d + 1)) * g from ⟨v, h, hle⟩)
  | succ r ih =>
    obtain ⟨g, hg, e⟩ := ih
    let x : ℝ := 1 / 2 ^ (r + d + 1)
    have hx : 0 ≤ x := by unfold x; positivity
    have hx' : x ≤ 1 / 4 := by
      unfold x
      apply one_div_le_one_div_of_le (by norm_num)
      exact (show (4 : ℝ) = 2 ^ 2 by norm_num).le.trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hgn : 0 ≤ g := nonneg_of_mul_nonneg_right (he.trans e) (by change 0 < 1 - x; linarith)
    rw [Nat.succ_add]
    refine ⟨_, ordinary hg, ?_⟩
    have t := extend_eta V hx hx' he' e hgn
    rwa [show (1 : ℝ) / 2 ^ ((r + d).succ + 1) = x / 2 by
      unfold x; rw [Nat.succ_eq_add_one, pow_succ _ (r + d + 1), div_mul_eq_div_div]]

theorem persist (h : Bound E V d v) (hd : 1 ≤ d)
    (he : 0 ≤ η) (he' : η ≤ 1 / 2) (hle : η ≤ (1 - 1 / 2 ^ (d + 1)) * v) (r : ℕ) :
    Bound E V (r + d) η := by
  obtain ⟨g, hg, e⟩ := persistent h hd he he' hle r
  have hp : (0 : ℝ) < 1 - 1 / 2 ^ (r + d + 1) := by
    rw [sub_pos]
    exact (div_lt_self (by norm_num) (one_lt_pow₀ (by norm_num) (by omega)))
  have hgn := nonneg_of_mul_nonneg_right (he.trans e) hp
  exact Valued.weaken hg (e.trans (mul_le_of_le_one_left hgn (by simp)))

end Shannon.Layer.Active
