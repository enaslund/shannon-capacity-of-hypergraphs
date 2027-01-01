module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Shannon capacity of complete 3-uniform hypergraphs

The rate k n for words over n letters grows to the optimal three-petal
sunflower base c₃. We work in the extended reals unless a finite bound
is supplied. The decimal endpoints are exact rational numbers.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Real Asymptotics

/-- A relation marking weak triples in a single coordinate. -/
abbrev Weak (α : Type) := α → α → α → Prop
variable {α ι : Type} {n : ℕ}

/-- Only diagonal index triples may be weak in every coordinate. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j l, (∀ c, H (w i c) (w j c) (w l c)) → i = j ∧ j = l
/-- Sizes of codes at a specified length. -/
def codeSizes (H : Weak α) (n : ℕ) : Set ℕ :=
  {k | ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α), IsCode H w ∧ k = @Fintype.card ι f}
/-- Roots of code sizes over all positive lengths. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}
/-- Shannon capacity. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- The cap-set relation uses addition modulo three. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0
/-- In a binary weak triple the number of ones is zero, one or three. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2

/-- A family of distinct sets with no three distinct members forming a sunflower. -/
def SunflowerFree (F : ι → Set (Fin n)) : Prop :=
  Function.Injective F ∧ ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
    ¬(F i ∩ F j = F j ∩ F k ∧ F j ∩ F k = F k ∩ F i)

namespace Complete

/-- All diagonal triples and all edges of the complete triple system. -/
def K (n : ℕ) : Weak (Fin n) := fun x y z =>
  (x = y ∧ y = z) ∨ (x ≠ y ∧ y ≠ z ∧ z ≠ x)
/-- The capacity on n letters. -/
def k (n : ℕ) : ℝ := capacity (K n)
/-- In the ordered variant, a nonconstant weak triple has a unique maximum. -/
def O (n : ℕ) : Weak (Fin n) := fun x y z =>
  (x = y ∧ y = z) ∨ (y < x ∧ z < x) ∨ (x < y ∧ z < y) ∨ (x < z ∧ y < z)
/-- Capacity for the ordered relation. -/
def o (n : ℕ) : ℝ := capacity (O n)

/-- Roots of code masses. A word contributes the product of its letter weights. -/
def massRates {α : Type} (H : Weak α) (w : α → ℝ) : Set ℝ :=
  {r | ∃ d : ℕ, 0 < d ∧ ∃ (ι : Type) (_f : Fintype ι) (v : ι → Fin d → α),
    IsCode H v ∧ r = (∑ i, ∏ j, w (v i j)) ^ (d⁻¹ : ℝ)}
/-- Supremum of the rates obtained by summing word weights. -/
def massCapacity {α : Type} (H : Weak α) (w : α → ℝ) : ℝ := sSup (massRates H w)

variable {d : ℕ}
/-- A coordinate separates a triple if exactly two of its letters agree. -/
def ExactlyTwo (x y z : Fin n) : Prop :=
  (x = y ∧ y ≠ z) ∨ (y = z ∧ z ≠ x) ∨ (z = x ∧ x ≠ y)
/-- Every three distinct words are separated in some coordinate. -/
def Independent (A : Finset (Fin d → Fin n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → z ≠ x →
    ∃ i, ExactlyTwo (x i) (y i) (z i)
/-- Maximum cardinality of a code of length d over n letters. -/
def alpha (n d : ℕ) : ℕ := sSup (codeSizes (K n) d)
/-- The d-th root of the maximum, used at positive lengths. -/
def alphaRate (n d : ℕ) : ℝ := (alpha n d : ℝ) ^ ((d : ℝ)⁻¹)

theorem independent_iff (A : Finset (Fin d → Fin n)) :
    Independent A ↔ IsCode (K n) (fun x : A => x.val) := sorry
theorem alpha_greatest (n d : ℕ) :
    IsGreatest {r | ∃ A : Finset (Fin d → Fin n), Independent A ∧ A.card = r} (alpha n d) := sorry
theorem k_eq_sup_alpha (n : ℕ) [NeZero n] : k n = ⨆ d : ℕ, alphaRate n (d + 1) := sorry
theorem alpha_limit (n : ℕ) [NeZero n] : Tendsto (alphaRate n) atTop (nhds (k n)) := sorry
theorem alpha_binary (d : ℕ) : alpha 2 d = 2 ^ d := sorry
theorem alpha_one (hn : 2 ≤ n) : alpha n 1 = 2 := sorry
theorem alpha_two (hn : 2 ≤ n) : alpha n 2 = 4 := sorry

/-- Possible sizes of sunflower-free families of r-sets on any finite ground set. -/
def Uniform.sizes (r : ℕ) : Set ℕ :=
  {m | ∃ (d : ℕ) (ι : Type) (f : Fintype ι) (A : ι → Set (Fin d)),
    SunflowerFree A ∧ (∀ i, (A i).ncard = r) ∧ @Fintype.card ι f = m}
/-- Maximum size of a sunflower-free family of r-sets. -/
def M₃ (r : ℕ) : ℕ := sSup (Uniform.sizes r)
/-- The r-th root of the uniform maximum, used at positive ranks. -/
def uniformRate (r : ℕ) : ℝ := (M₃ r : ℝ) ^ ((r : ℝ)⁻¹)
/-- Every sunflower-free family of r-sets, r positive, has size at most b^r. -/
def UniformBound (b : ℝ) : Prop :=
  ∀ {d r : ℕ}, 0 < r → ∀ {ι : Type} [Fintype ι] (A : ι → Set (Fin d)),
    SunflowerFree A → (∀ i, (A i).ncard = r) → (Fintype.card ι : ℝ) ≤ b ^ r

/-- Roots of sunflower-free family sizes for positive uniformities. -/
def uniformRates : Set EReal :=
  {x | ∃ (d r : ℕ), 0 < r ∧ ∃ (ι : Type) (f : Fintype ι) (A : ι → Set (Fin d)),
    SunflowerFree A ∧ (∀ i, (A i).ncard = r) ∧
    x = (↑((@Fintype.card ι f : ℝ) ^ (r⁻¹ : ℝ)) : EReal)}
/-- The optimal exponential base for the three-petal sunflower problem. -/
def c₃ : EReal := sSup uniformRates

theorem M₃_greatest (r : ℕ) : IsGreatest (Uniform.sizes r) (M₃ r) := sorry
theorem alpha_le_M₃ (n d : ℕ) : alpha n d ≤ M₃ d := sorry
theorem c₃_le_iff {b : ℝ} (hb : 0 ≤ b) : c₃ ≤ (b : EReal) ↔ UniformBound b := sorry
theorem uniform_iff {b : ℝ} (hb : 0 ≤ b) :
    UniformBound b ↔ ∀ n : ℕ, [NeZero n] → k n ≤ b := sorry
theorem c₃_eq_uniform : c₃ = ⨆ r : ℕ, (uniformRate (r + 1) : EReal) := sorry
theorem c₃_eq : c₃ = ⨆ n : ℕ, (k (n + 1) : EReal) := sorry
theorem c₃_eq_ordered : c₃ = ⨆ n : ℕ, (o (n + 1) : EReal) := sorry
theorem o_le_k (n : ℕ) [NeZero n] : o n ≤ k n := sorry
theorem tendsto_o : Tendsto (fun n => (o n : EReal)) atTop (nhds c₃) := sorry
theorem limits : Tendsto (fun n => (k n : EReal)) atTop (nhds c₃) ∧
    Tendsto (fun r => (↑((M₃ r : ℝ) ^ ((r : ℝ)⁻¹)) : EReal)) atTop (nhds c₃) := sorry
/-- Both word length and alphabet size may grow at arbitrary relative speeds. -/
theorem joint_limit :
    Tendsto (fun nd : ℕ × ℕ => (alphaRate nd.1 nd.2 : EReal)) atTop (nhds c₃) := sorry
theorem sqrt_ten_le_c₃ : (↑(√10) : EReal) ≤ c₃ := sorry
theorem gap_extended (hn : 2 ≤ n) : (k n : EReal) + 1 / c₃^(n - 2) ≤ c₃ := sorry
theorem k_strict {n m : ℕ} (hn : 0 < n) (hnm : n < m) : k n < k m := sorry
theorem k_lt_c₃ (n : ℕ) [NeZero n] : (k n : EReal) < c₃ := sorry
theorem binary_threshold {b : ℝ} (hb : 0 ≤ b) :
    massCapacity S2 ![b, 1] = b ↔ c₃ ≤ (b : EReal) := sorry
theorem c₃_eq_fixed :
    c₃ = sInf ((fun t : ℝ => (t : EReal)) ''
      {t : ℝ | 1 ≤ t ∧ massCapacity S2 ![t, 1] = t}) := sorry

open scoped Classical in
/-- The usual sunflower threshold. The ground type may itself be infinite. -/
def SunflowerBound (b : ℝ) : Prop :=
  ∀ (r : ℕ) (α : Type) (F : Finset (Finset α)), (∀ A ∈ F, A.card = r) →
    b^r < (F.card : ℝ) → ∃ G ⊆ F, G.card = 3 ∧ ∃ K : Finset α,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K
theorem sunflower_iff_capacities {b : ℝ} (hb : 0 ≤ b) :
    SunflowerBound b ↔ ∀ n : ℕ, [NeZero n] → k n ≤ b := sorry
theorem real_supremum {b : ℝ} (hb : 0 ≤ b) (h : SunflowerBound b) :
    ∃ c : ℝ, c₃ = (c : EReal) ∧ (⨆ n : ℕ, k (n + 1)) = c ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ SunflowerBound t} c ∧
      Tendsto k atTop (nhds c) ∧
      Tendsto (fun nd : ℕ × ℕ => alphaRate nd.1 nd.2) atTop (nhds c) := sorry
/-- Given any uniform exponential bound the limits also hold in ℝ. -/
theorem real_limits {b : ℝ} (hb : 0 ≤ b) (h : UniformBound b) :
    ∃ c : ℝ, c₃ = (c : EReal) ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ UniformBound t} c ∧
      IsLeast {t : ℝ | 1 ≤ t ∧ massCapacity S2 ![t, 1] = t} c ∧
      Tendsto k atTop (nhds c) ∧ Tendsto o atTop (nhds c) ∧
      Tendsto uniformRate atTop (nhds c) ∧
      ∀ n : ℕ, 2 ≤ n → k n + 1 / c^(n - 2) ≤ c := sorry
/-- A family on d points gives an explicit lower bound at every alphabet size. -/
theorem family_bound {d r n : ℕ} {ι : Type} [Fintype ι]
    {A : ι → Set (Fin d)} (hA : SunflowerFree A) (hu : ∀ i, (A i).ncard = r)
    (hr : 0 < r) (hn : 0 < n) :
    (Fintype.card ι : ℝ) ^ ((1 - (1 - (r : ℝ) / d)^(n - 1)) / (r : ℝ)) ≤ k n := sorry

/-! ## Binary constructions and four letters -/

theorem geometric (hn : 2 ≤ n) :
    let q := capacity S2 - 1
    (∑ i ∈ Finset.range (n - 2), q ^ i) + 2 * q ^ (n - 2) ≤ k n := sorry
theorem sunflower_of_four {q : ℝ} (hq : 0 ≤ q) (h : k 4 < 1 + q + 2 * q ^ 2) :
    capacity S2 < 1 + q := sorry
theorem binary_strict_step (n : ℕ) [NeZero n] :
    k n < massCapacity S2 ![k n, 1] ∧ massCapacity S2 ![k n, 1] ≤ k (n + 1) := sorry
theorem binary_six_step {x : ℝ} (hx : 0 < x) :
    10 * x^3 * massCapacity S2 ![x^3 / 10, 1] ≤ massCapacity S2 ![x, 1] ^ 6 := sorry
/-- The weighted input and the transfer from the thirteen-word construction. -/
theorem binary_return_refined :
    1.649559634484861 < massCapacity S2 ![1.1071233555974, 1] := sorry
theorem four_of_mass {u t f : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hf : f ≤ massCapacity S2 ![u, 1]) (hr : u * (2*t + 4) ≤ 4*t)
    (hs : u * (t * (2*t + 1)) ≤ u * (2*t + 4) + 4*t * (f - 1)) :
    2*t + 1 ≤ k 4 ^ 2 := sorry
theorem four_closed :
    let q := 4 * capacity S2 - 3
    1 + (q + √(q^2 + 32)) / 2 ≤ k 4 ^ 2 := sorry
theorem projective : 2 * k 4 ≤ k 3 ^ 2 := sorry

/-! ## Finite alphabets -/

theorem k_one : k 1 = 1 := sorry
theorem k_two : k 2 = 2 := sorry
theorem K_three : K 3 = C3 := sorry
theorem k_three : k 3 = capacity C3 := sorry
theorem ternary_cube {t : ℝ} (ht : 0 < t) : k 3 ^ 3 * t ^ 2 ≤ (1 + t + t^2) ^ 3 := sorry
theorem ternary_exact : k 3 ^ 3 ≤ (5589 + 891 * √33) / 512 := sorry
theorem upper_three : k 3 < 2.755104613023633001 := sorry
theorem above_three (hn : 20 ≤ n) : 3 < k n := sorry
theorem alpha_above_three : ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, 20 ≤ n → 3^d < alpha n d := sorry

/-! Strict intervals for the finite alphabets in the source table. -/

theorem interval_4 : 2.441271042380505 < k 4 ∧ k 4 < 3.494075659390222 := sorry
theorem interval_5 : 2.547825616157385 < k 5 ∧ k 5 < 4.155876207173069 := sorry
theorem interval_6 : 2.629403860106988 < k 6 ∧ k 6 < 4.755081724803428 := sorry
theorem interval_7 : 2.693724619772891 < k 7 ∧ k 7 < 5.302393540636391 := sorry
theorem interval_8 : 2.74647075521646 < k 8 ∧ k 8 < 5.806769841224131 := sorry
theorem interval_9 : 2.790432340107149 < k 9 ∧ k 9 < 6.275475648965431 := sorry
theorem interval_10 : 2.827363597157237 < k 10 ∧ k 10 < 6.607452135084 := sorry
theorem interval_11 : 2.858593165801435 < k 11 ∧ k 11 < 6.901144519169 := sorry
theorem interval_12 : 2.885305772869207 < k 12 ∧ k 12 < 7.173195086806 := sorry
theorem interval_13 : 2.908377834679966 < k 13 ∧ k 13 < 7.419695310537 := sorry
theorem interval_14 : 2.928325730777562 < k 14 ∧ k 14 < 7.648269150939 := sorry
theorem interval_15 : 2.945608653185484 < k 15 ∧ k 15 < 7.864810371021 := sorry
theorem interval_16 : 2.960741571500384 < k 16 ∧ k 16 < 8.070232088962 := sorry
theorem interval_17 : 2.974157958109531 < k 17 ∧ k 17 < 8.269322245022 := sorry
theorem interval_18 : 2.986103150761327 < k 18 ∧ k 18 < 8.459204826362 := sorry
theorem interval_19 : 2.996881543294099 < k 19 ∧ k 19 < 8.640206184333 := sorry
theorem interval_20 : 3.006669665081089 < k 20 ∧ k 20 < 8.812886447705 := sorry
theorem interval_21 : 3.015577936172202 < k 21 ∧ k 21 < 8.978168987368 := sorry
theorem interval_22 : 3.023704813242526 < k 22 ∧ k 22 < 9.137316385945 := sorry
theorem interval_23 : 3.031137186045813 < k 23 ∧ k 23 < 9.295074894648 := sorry
theorem interval_24 : 3.03795494431808 < k 24 ∧ k 24 < 9.45069933439 := sorry
theorem interval_25 : 3.044215099508392 < k 25 ∧ k 25 < 9.596984529698 := sorry
theorem interval_26 : 3.04997244073424 < k 26 ∧ k 26 < 9.969108324073773 := sorry
theorem interval_30 : 3.068991209958427 < k 30 ∧ k 30 < 10.504614388177038 := sorry
theorem interval_32 : 3.076601567822858 < k 32 ∧ k 32 < 10.753026436941449 := sorry
theorem interval_40 : 3.098476742051001 < k 40 ∧ k 40 < 11.647304939090766 := sorry
theorem interval_48 : 3.112434462977813 < k 48 ∧ k 48 < 12.421734883363297 := sorry
theorem interval_50 : 3.115180928883419 < k 50 ∧ k 50 < 12.60091898033459 := sorry
theorem interval_64 : 3.129088622437638 < k 64 ∧ k 64 < 13.732700102337857 := sorry
theorem interval_100 : 3.144825293563111 < k 100 ∧ k 100 < 16.010563646460989 := sorry
theorem interval_128 : 3.15019751698165 < k 128 ∧ k 128 < 17.414901555307676 := sorry
theorem interval_256 : 3.158044455083716 < k 256 ∧ k 256 < 22.010445125684431 := sorry
theorem interval_512 : 3.160826547546577 < k 512 ∧ k 512 < 27.772963507589735 := sorry

/-! ## Uniform bounds and their asymptotics -/

theorem lower_9618 (hn : 0 < n) :
    √10 * exp (-9.618 * (n : ℝ)^(-(log 3 / log 2))) < k n := sorry
theorem lower_curve (hn : 0 < n) :
    √10 * exp (-9.36 * ((n : ℝ) + 2)^(-(log 3 / log 2))) < k n := sorry
theorem bounds_refined (hn : 4 ≤ n) :
    √10 * exp (-9.36 * ((n : ℝ) + 3 + 1.125 * log ((n : ℝ) + 6))^(-(log 3 / log 2))) < k n ∧
    k n < (41.9847 * (n : ℝ) - 0.1)^((1 : ℝ) / 3) ∧ k n ≤ 1 + 2 * √((n : ℝ) - 2) := sorry
theorem lower_envelope_tendsto :
    Tendsto (fun n : ℕ => √10 * exp (-9.36 * ((n : ℝ) + 3 + 1.125 * log ((n : ℝ) + 6)) ^
      (-(log 3 / log 2)))) atTop (nhds (√10)) := sorry
theorem lower_log_tail (hn : 512 ≤ n) :
    √10 * exp (-9.36 * ((n : ℝ) + 10.9 + 1.125 * log (((n : ℝ) + 12.025) / 524.025))^
      (-(log 3 / log 2))) < k n := sorry

/-- Exponent log₃ 2 in the continuation from an arbitrary lower bound. -/
def Growth.δ := log 2 / log 3
/-- Restart from any strict lower estimate between zero and √10. -/
theorem lower_restart {m n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    {b : ℝ} (hb : 0 < b) (h : b < k m) (hs : b < √10) :
    √10 * exp (-(((log (√10 / b))^(-Growth.δ) + 0.38027 * Growth.δ * ((n : ℝ) - m))^
      (-(log 3 / log 2)))) < k n := sorry

theorem square_root (hn : 3 ≤ n) : k n ≤ 1 + 2 * √((n : ℝ) - 2) := sorry
theorem cube_root (hn : 4 ≤ n) : k n ^ 3 < 42.10676814 * (n : ℝ) - 103.96861125 := sorry
theorem cube_refined (hn : 4 ≤ n) : k n ^ 3 ≤ 42.106768139 * ((n : ℝ) - 2.4691662611) := sorry
theorem cube_uniform (hn : 4 ≤ n) : k n ^ 3 < 41.9847 * (n : ℝ) - 0.1 := sorry
theorem cube_log (hn : 4 ≤ n) :
    k n ^ 3 < ((n : ℝ) - 2.4999) *
      (41.852738837631 + 1.518773872 / (log ((n : ℝ) - 2.4999) - 0.327708)) := sorry
theorem cube_eventually_of_lt {L : ℝ} (hL : 41.852738837631 < L) :
    ∀ᶠ n : ℕ in atTop, k n ^ 3 < L * ((n : ℝ) - 2.4999) := sorry
theorem k_isBigO : k =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) := sorry
theorem alpha_uniform (hn : 4 ≤ n) (hd : 0 < d) :
    (alpha n d : ℝ) ^ 3 < (41.9847 * (n : ℝ) - 0.1)^d := sorry
theorem clifford (hn : 4 ≤ n) {s a : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 1 ≤ a) :
    k n ≤ (1 + ((n : ℝ) - 1) * a^(-(1 - s) / s))^s *
      ((n : ℝ) - 4 + 2*a + 2/a)^(1 - s) := sorry

/-- Eventually the finite maxima also satisfy both sides of the estimates. -/
theorem alpha_refined (hn : 4 ≤ n) :
    ∀ᶠ d : ℕ in atTop,
      (√10 * exp (-9.36 * ((n : ℝ) + 3 + 1.125 * log ((n : ℝ) + 6))^(-(log 3 / log 2))))^d <
        (alpha n d : ℝ) ∧
      (alpha n d : ℝ)^3 < (41.9847 * (n : ℝ) - 0.1)^d ∧
      (alpha n d : ℝ) ≤ (1 + 2 * √((n : ℝ) - 2))^d := sorry

/-! ## Weights on complete and ordered alphabets -/

theorem square_root_mass (hn : 3 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Monotone w) :
    massCapacity (K n) w ≤ w (Fin.castLE hn 0).rev +
      2 * √((∑ i, w i ^ 2) - w (Fin.castLE hn 0) ^ 2 - w (Fin.castLE hn 1) ^ 2) := sorry
theorem cube_root_mass (hn : 4 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Monotone w) (h : ∃ i, 0 < w i) :
    massCapacity (K n) w ^ 3 < 42.10676814 * ((∑ i, w i ^ 3) - w (Fin.castLE hn 0) ^ 3
      - 0.808176 * w (Fin.castLE hn 1) ^ 3 - 0.409142 * w (Fin.castLE hn 2) ^ 3) := sorry
theorem ordered_mass (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (σ τ : Equiv.Perm (Fin n)) :
    massCapacity (O n) (w ∘ σ) ≤ massCapacity (K n) w ∧
    massCapacity (K n) w ≤ (1 + 1 / (n : ℝ)) ^ n * massCapacity (O n) (w ∘ τ) := sorry

end Complete
end Shannon
