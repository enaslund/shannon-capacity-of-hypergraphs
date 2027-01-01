module

public import Shannon.Capacity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous slopes of log capacity

Write F(v) for the log capacity of a product with multiplicities v.
We want to price one more copy of each factor i by the increment
F(v + eᵢ) − F(v), using the same v for every factor.

Superadditivity and exact scaling imply that each forward increment
is at most its backward counterpart. Along each line of a lattice cube
the gaps telescope. Averaging gives a point where all gaps are small.
Centering the search near N² copies of the target t makes its increment
close to F(eₜ) as well (`common_context`).

Pass to a convergent subsequence. For a product of at most m factors,
the increment at m copies of the context lies between the sums of the
forward and backward increments (`lower`, `upper_step`). In the limit
these sums agree, so log prices add on products (`Limit.prices`).
-/

namespace Shannon

open Finset Filter Topology

namespace Slopes

variable {ι : Type} [DecidableEq ι]

/-- A single copy of factor i. -/
def e (i : ι) : ι → ℕ := Pi.single i 1

/-- Algebraic hypotheses on a logarithmic product growth function. -/
structure Growth (ι : Type) [DecidableEq ι] where
  F : (ι → ℕ) → ℝ
  upper : ι → ℝ
  power : ∀ (m : ℕ) v, F (m • v) = m * F v
  super : ∀ v w, F v + F w ≤ F (v + w)
  bound : ∀ z i, F (z + e i) - F z ≤ upper i

namespace Growth

variable (G : Growth ι)

/-- Forward increment and difference of the adjacent increments. -/
def step (z : ι → ℕ) (i : ι) := G.F (z + e i) - G.F z

def gap (z : ι → ℕ) (i : ι) := G.step (z - e i) i - G.step z i

theorem step_lower (z : ι → ℕ) (i : ι) : G.F (e i) ≤ G.step z i :=
  le_sub_iff_add_le'.mpr (G.super _ _)

theorem step_upper (z : ι → ℕ) (i : ι) : G.step z i ≤ G.upper i :=
  G.bound _ _

theorem sub_e_add {z : ι → ℕ} (hz : ∀ i, e i ≤ z) (i : ι) :
    z - e i + e i = z := by
  ext j
  exact Nat.sub_add_cancel (hz i j)

theorem gap_nonneg {z : ι → ℕ} (hz : ∀ i, e i ≤ z) (i : ι) :
    0 ≤ G.gap z i := by
  have h := G.super (z - e i) (z + e i)
  have h' : z - e i + (z + e i) = 2 • z := by
    rw [add_comm z (e i), ← add_assoc, sub_e_add hz i, two_smul]
  rw [h', G.power] at h
  unfold gap step
  rw [sub_e_add hz i]
  push_cast at h
  linarith

theorem super_sum (s : Finset ι) (v : ι → ι → ℕ) :
    ∑ i ∈ s, G.F (v i) ≤ G.F (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h := G.power 0 (0 : ι → ℕ)
    simp at h
    simp [h]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (add_le_add le_rfl ih).trans (G.super _ _)

variable [Fintype ι]

/-- Mixtures of at most m translated contexts. -/
theorem mixture (z k : ι → ℕ) (m : ℕ) (hk : ∑ i, k i ≤ m) (w : ι → ι → ℕ) :
    (m : ℝ) * G.F z + ∑ i, (k i : ℝ) * (G.F (w i) - G.F z) ≤
      G.F ((m - ∑ i, k i) • z + ∑ i, k i • w i) := by
  refine le_trans ?_ (G.super _ _)
  have hs := G.super_sum univ (fun i => k i • w i)
  simp only [G.power] at hs
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [G.power, Nat.cast_sub hk, Nat.cast_sum]
  simp only [mul_sub, sum_sub_distrib, sub_mul, sum_mul]
  linarith

/-- The directional lower bound has no error for nonnegative directions. -/
theorem lower (z k : ι → ℕ) (m : ℕ) (hk : ∑ i, k i ≤ m) :
    (m : ℝ) * G.F z + ∑ i, (k i : ℝ) * G.step z i ≤ G.F (m • z + k) := by
  have h := G.mixture z k m hk (fun i => z + e i)
  suffices he : (m - ∑ i, k i) • z + ∑ i, k i • (z + e i) = m • z + k by
    rw [he] at h
    exact h
  simp only [smul_add, sum_add_distrib, ← sum_smul, ← add_assoc, ← add_smul,
    Nat.sub_add_cancel hk]
  congr 1
  ext i
  simp [Finset.sum_apply, e, Pi.single_apply]

/-- Reflect the mixture at mz, then use exact scaling at 2mz. -/
theorem upper_step {z : ι → ℕ} (hz : ∀ i, e i ≤ z) (k : ι → ℕ)
    (m : ℕ) (hk : ∑ i, k i ≤ m) :
    G.F (m • z + k) ≤ (m : ℝ) * G.F z + ∑ i, (k i : ℝ) * G.step (z - e i) i := by
  let y := (m - ∑ i, k i) • z + ∑ i, k i • (z - e i)
  have he : y + k = m • z := by
    have decomp : ∑ i, k i • e i = k := by
      ext i
      simp [Finset.sum_apply, e, Pi.single_apply]
    unfold y
    rw [add_assoc]
    conv_lhs => rhs; rhs; rw [← decomp]
    rw [← sum_add_distrib]
    simp only [← smul_add, sub_e_add hz, ← sum_smul,
      ← add_smul, Nat.sub_add_cancel hk]
  have h := G.mixture z k m hk (fun i => z - e i)
  have h' := G.super y (m • z + k)
  rw [add_comm (m • z) k, ← add_assoc, he, ← two_smul ℕ, G.power, G.power] at h'
  rw [add_comm k (m • z)] at h'
  change _ ≤ G.F y at h
  have hstep (i : ι) : G.step (z - e i) i = G.F z - G.F (z - e i) := by
    rw [step, sub_e_add hz i]
  simp only [hstep, mul_sub, sum_sub_distrib]
  simp only [mul_sub, sum_sub_distrib] at h
  push_cast at h'
  linarith

theorem upper_add (base v : ι → ℕ) :
    G.F (base + v) ≤ G.F base + ∑ i, (v i : ℝ) * G.upper i := by
  have h1 (z : ι → ℕ) (i : ι) (n : ℕ) :
      G.F (z + n • e i) ≤ G.F z + (n : ℝ) * G.upper i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
      linarith [G.bound (z + n • e i) i]
  have hs (s : Finset ι) :
      G.F (base + ∑ i ∈ s, v i • e i) ≤ G.F base + ∑ i ∈ s, (v i : ℝ) * G.upper i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, add_comm (v a • e a), ← add_assoc]
      linarith [h1 (base + ∑ i ∈ s, v i • e i) a (v a)]
  have hv : ∑ i, v i • e i = v := by
    ext i
    simp [Finset.sum_apply, e, Pi.single_apply]
  simpa only [hv] using hs univ

/-- The forward increments evaluated at their own multiplicities
underestimate the value of the entire context. -/
theorem euler (z : ι → ℕ) : ∑ i, (z i : ℝ) * G.step z i ≤ G.F z := by
  have h := G.lower z z (∑ i, z i) le_rfl
  rw [← succ_nsmul, G.power, Nat.cast_succ] at h
  linarith

def budget := ∑ i, (G.upper i - G.F (e i))

theorem target_estimate (t : ι) (N : ℕ) (v : ι → ℕ) (hv : ∀ i, v i ≤ N) :
    let z := (N ^ 2) • e t + v
    (N : ℝ) ^ 2 * (G.step z t - G.F (e t)) ≤ N * G.budget := by
  intro z
  have h1 : (N : ℝ) ^ 2 * G.step z t + ∑ i, (v i : ℝ) * G.step z i ≤ G.F z := by
    have h := G.euler z
    have hz (i : ι) : z i = (N ^ 2) * (e t i) + v i := rfl
    simp only [hz, Nat.cast_add, add_mul, sum_add_distrib] at h
    simpa [e, Pi.single_apply] using h
  have h2 := G.upper_add ((N ^ 2) • e t) v
  rw [G.power, Nat.cast_pow] at h2
  have h3 : ∑ i, (v i : ℝ) * G.upper i - ∑ i, (v i : ℝ) * G.step z i ≤ N * G.budget := by
    unfold budget
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sub]
    exact mul_le_mul (by exact_mod_cast hv i) (sub_le_sub_left (G.step_lower z i) _)
      (sub_nonneg.mpr (G.step_upper z i)) (Nat.cast_nonneg _)
  change G.F z ≤ _ at h2
  linarith

/-- All lattice contexts obtained by shifting each coordinate by 1 through N. -/
def cube {N : ℕ} (base : ι → ℕ) (f : ι → Fin N) : ι → ℕ :=
  base + fun i => (f i).val + 1

omit [Fintype ι] in
theorem cube_pos {N : ℕ} (base : ι → ℕ) (f : ι → Fin N) (i : ι) :
    e i ≤ cube base f := by
  intro j
  simp only [cube, e, Pi.single_apply, Pi.add_apply]
  split <;> omega

theorem sum_cube_gap (base : ι → ℕ) {N : ℕ} (hN : 0 < N) (i : ι) :
    ∑ f : ι → Fin N, G.gap (cube base f) i ≤
      ∑ _f : ι → Fin N, (G.upper i - G.F (e i)) / N := by
  let split := (Equiv.piSplitAt i (fun _ => Fin N)).symm
  rw [← split.sum_comp, ← split.sum_comp (fun _ => (G.upper i - G.F (e i)) / N),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  apply sum_le_sum
  intro y _
  let line : ℕ → ι → ℕ := fun n j =>
    base j + if h : j = i then n else (y ⟨j, h⟩).val + 1
  have eq (a : Fin N) : cube base (split (a, y)) = line a.val + e i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [cube, split, Equiv.piSplitAt_symm_apply, line, e, add_assoc]
    · simp [cube, split, Equiv.piSplitAt_symm_apply, line, e, hj]
  have line_succ (m : ℕ) : line (m + 1) = line m + e i := by
    ext j
    by_cases hj : j = i <;> simp [line, e, hj, add_assoc]
  have hg (a : Fin N) : G.gap (cube base (split (a, y))) i =
      G.step (line a.val) i - G.step (line (a.val + 1)) i := by
    rw [gap, eq, line_succ]
    congr 2
    ext j
    simp
  simp only [hg]
  rw [Fin.sum_univ_eq_sum_range (fun m => G.step (line m) i - G.step (line (m + 1)) i) N,
    sum_range_sub' (fun m => G.step (line m) i),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)]
  exact sub_le_sub (G.step_upper _ _) (G.step_lower _ _)

theorem exists_cube (base : ι → ℕ) {N : ℕ} (hN : 0 < N) :
    ∃ f : ι → Fin N, ∑ i, G.gap (cube base f) i ≤ G.budget / N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h : ∑ f : ι → Fin N, ∑ i, G.gap (cube base f) i ≤
      ∑ _f : ι → Fin N, G.budget / N := by
    have hb : G.budget / N = ∑ i, (G.upper i - G.F (e i)) / N := by
      simp only [budget, div_eq_mul_inv, sum_mul]
    rw [hb]
    rw [sum_comm, sum_comm (f := fun (_ : ι → Fin N) i => (G.upper i - G.F (e i)) / N)]
    exact sum_le_sum fun i _ => G.sum_cube_gap base hN i
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨f, hf⟩

/-- All one-step gaps can be made small simultaneously, while the target
increment approaches the isolated one-factor value. -/
theorem common_context (t : ι) {N : ℕ} (hN : 0 < N) :
    ∃ z : ι → ℕ, (∀ i, e i ≤ z) ∧ (∀ i, G.gap z i ≤ G.budget / N) ∧
      G.step z t - G.F (e t) ≤ G.budget / N := by
  obtain ⟨f, hf⟩ := G.exists_cube ((N ^ 2) • e t) hN
  refine ⟨_, cube_pos ((N ^ 2) • e t) f, ?_, ?_⟩
  · intro i
    exact (single_le_sum (fun j _ => G.gap_nonneg (cube_pos _ f) j) (mem_univ i)).trans hf
  · have hp : 0 < (N : ℝ) := by exact_mod_cast hN
    apply (le_div_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ hp
    have h := G.target_estimate t N (fun i => (f i).val + 1) (fun i => (f i).isLt)
    unfold cube
    dsimp only at h
    linarith

/-- A single sequence of contexts is used for every member of the family. -/
structure Limit (t : ι) where
  z : ℕ → ι → ℕ
  L : ι → ℝ
  positive : ∀ n i, e i ≤ z n
  forward : ∀ i, Tendsto (fun n => G.step (z n) i) atTop (𝓝 (L i))
  backward : ∀ i, Tendsto (fun n => G.step (z n - e i) i) atTop (𝓝 (L i))
  target : L t = G.F (e t)

/-- Existence of simultaneous limiting slopes, exact at the chosen target. -/
theorem simultaneous (t : ι) : Nonempty (G.Limit t) := by
  choose z hz hg ht using fun n : ℕ => G.common_context t (Nat.succ_pos n)
  have hb : ∀ n, G.step (z n) ∈ Set.Icc (fun i => G.F (e i)) G.upper :=
    fun n => ⟨G.step_lower _, G.step_upper _⟩
  obtain ⟨L, hL, f, hf, hconv⟩ := isCompact_Icc.tendsto_subseq hb
  have lim (i : ι) : Tendsto (fun n => G.step (z (f n)) i) atTop (𝓝 (L i)) :=
    tendsto_pi_nhds.mp hconv i
  have hcast : Tendsto (fun n => (↑(f n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hf.tendsto_atTop)
  have hsmall : Tendsto (fun n => G.budget / ↑(f n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  refine ⟨fun n => z (f n), L, fun n => hz (f n), lim, ?_, ?_⟩
  · intro i
    have hupper := (lim i).add hsmall
    rw [add_zero] at hupper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (lim i) hupper
    · exact fun n => sub_nonneg.mp (G.gap_nonneg (hz (f n)) i)
    · exact fun n => sub_le_iff_le_add'.mp (hg (f n) i)
  · have h := le_of_tendsto_of_tendsto' ((lim t).sub_const (G.F (e t))) hsmall
      (fun n => ht (f n))
    exact le_antisymm (sub_nonpos.mp h) (hL.1 t)

namespace Limit

variable {G : Growth ι} {t : ι} (A : G.Limit t)

omit [Fintype ι] in
theorem sandwich (i : ι) : G.F (e i) ≤ A.L i ∧ A.L i ≤ G.upper i :=
  ⟨ge_of_tendsto' (A.forward i) fun _ => G.step_lower _ i,
   le_of_tendsto' (A.forward i) fun _ => G.step_upper _ i⟩

/-- Products of kᵢ copies of each factor are priced by the same limiting
slopes, even when all the factors are different. -/
theorem prices (m : ℕ) (k : ι → ℕ) (hk : ∑ i, k i ≤ m) :
    Tendsto (fun n => G.F (m • A.z n + k) - m * G.F (A.z n)) atTop
      (𝓝 (∑ i, (k i : ℝ) * A.L i)) := by
  have lo := tendsto_finsetSum univ (fun i _ => (A.forward i).const_mul (k i : ℝ))
  have hi := tendsto_finsetSum univ (fun i _ => (A.backward i).const_mul (k i : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · exact fun n => le_sub_iff_add_le'.mpr (G.lower (A.z n) k m hk)
  · exact fun n => sub_le_iff_le_add'.mpr (G.upper_step (A.positive n) k m hk)

theorem single_price (i : ι) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n => G.F (m • A.z n + e i) - m * G.F (A.z n)) atTop (𝓝 (A.L i)) := by
  simpa [e, Pi.single_apply] using A.prices m (e i)
    (by simpa [e, Pi.single_apply] using Nat.succ_le_of_lt hm)

/-- Equal products in every context have equal prices. -/
theorem product (i j k : ι)
    (h : ∀ z, G.F (z + e k) = G.F (z + (e i + e j))) :
    A.L k = A.L i + A.L j := by
  have hc : ∑ a, (e i + e j) a ≤ 2 := by
    simp [e, Pi.single_apply, sum_add_distrib]
  have lim := A.prices 2 (e i + e j) hc
  have he : ∑ a, ((e i + e j) a : ℝ) * A.L a = A.L i + A.L j := by
    simp [e, Pi.single_apply, add_mul, sum_add_distrib]
  rw [he] at lim
  refine tendsto_nhds_unique_of_eventuallyEq (A.single_price k 2 (by decide)) lim ?_
  exact Eventually.of_forall fun n => congrArg (fun x => x - (2 : ℕ) * G.F (A.z n)) (h _)

omit [Fintype ι] in
theorem compare (i j : ι) (c : ℝ) (h : ∀ z, G.F (z + e i) ≤ G.F (z + e j) + c) :
    A.L i ≤ A.L j + c := by
  apply le_of_tendsto_of_tendsto' (A.forward i) ((A.forward j).add_const c)
  intro n
  change G.step (A.z n) i ≤ G.step (A.z n) j + c
  unfold step
  linarith [h (A.z n)]

/-- A product of blocks with labels in β and weights 2^(w i). The hypothesis
is a finite-context bound: if every word has the stated lower price in its
second context, then the corresponding quotient can be lifted to the two
contexts. This implication requires a separate argument about the codes. -/
theorem quotient {β : Type} [Finite β] (P Q : ι) (B : β → ι) (w : β → ℝ)
    (lift : ∀ (z : ι → ℕ) (c : ℝ),
      (∀ (m : ℕ) (labels : Fin m → β),
        (m : ℝ) * (G.F z + c) + ∑ j, w (labels j) ≤
          G.F (m • z + ∑ j, e (B (labels j)))) →
      G.F (z + e Q) + G.F z + c ≤ G.F (2 • z + e P))
    (r : ℝ) (h : ∀ i, w i + r ≤ A.L (B i)) :
    A.L Q + r ≤ A.L P := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have he : ∀ᶠ n in atTop, ∀ i, w i + (r - δ) < G.step (A.z n) (B i) := by
    rw [eventually_all]
    exact fun i => (A.forward _).eventually_const_lt (by linarith [h i])
  apply le_of_tendsto_of_tendsto ((A.forward Q).add_const r)
    ((A.single_price P 2 (by decide)).add_const δ)
  filter_upwards [he] with n hn
  have h' := lift (A.z n) (r - δ)
  suffices hb : ∀ (m : ℕ) (labels : Fin m → β),
      (m : ℝ) * (G.F (A.z n) + (r - δ)) + ∑ j, w (labels j) ≤
        G.F (m • A.z n + ∑ j, e (B (labels j))) by
    specialize h' hb
    unfold step
    push_cast
    linarith
  intro m labels
  have hs : ∑ j, G.F (A.z n + e (B (labels j))) ≤
      G.F (∑ j, (A.z n + e (B (labels j)))) := by
    induction (univ : Finset (Fin m)) using Finset.induction_on with
    | empty =>
      have h0 := G.power 0 (0 : ι → ℕ)
      simp at h0
      simp [h0]
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (add_le_add le_rfl ih).trans (G.super _ _)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin] at hs
  refine le_trans ?_ hs
  have hm := sum_le_sum (s := univ) (fun j _ =>
    show G.F (A.z n) + (r - δ) + w (labels j) ≤ G.F (A.z n + e (B (labels j))) from by
      have hc := hn (labels j)
      unfold step at hc
      linarith)
  simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add] using hm

/-- Return from binary logs to positive values. -/
noncomputable def value (i : ι) : ℝ := (2 : ℝ) ^ A.L i

theorem value_product (i j k : ι)
    (h : ∀ z, G.F (z + e k) = G.F (z + (e i + e j))) :
    A.value k = A.value i * A.value j := by
  simp only [value, A.product i j k h, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

omit [Fintype ι] in
theorem value_tendsto (i : ι) :
    Tendsto (fun n => (2 : ℝ) ^ (G.step (A.z n) i)) atTop (𝓝 (A.value i)) :=
  tendsto_const_nhds.rpow (A.forward i) (.inl (by norm_num))

omit [Fintype ι] in
theorem union_lower (i j k : ι)
    (h : ∀ z, (2 : ℝ) ^ G.F (z + e i) + 2 ^ G.F (z + e j) ≤ 2 ^ G.F (z + e k)) :
    A.value i + A.value j ≤ A.value k := by
  apply le_of_tendsto_of_tendsto' ((A.value_tendsto i).add (A.value_tendsto j))
    (A.value_tendsto k)
  intro n
  simp only [step, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← add_div]
  exact div_le_div_of_nonneg_right (h _) (by positivity)

theorem word_upper (z : ι → ℕ) (hz : ∀ i, e i ≤ z) {m : ℕ} (v : Fin m → ι) :
    G.F (m • z + ∑ j, e (v j)) ≤
      (m : ℝ) * G.F z + ∑ j, G.step (z - e (v j)) (v j) := by
  have hn : ∑ i, (∑ j, e (v j)) i ≤ m := by
    simp only [Finset.sum_apply]
    rw [sum_comm]
    simp [e, Pi.single_apply]
  refine le_trans (G.upper_step hz _ _ hn) ?_
  apply le_of_eq
  congr 1
  simp only [Finset.sum_apply, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  simp [e, Pi.single_apply]

/-- The slice hypothesis says that each strict lower rate y for the union
is witnessed at some power m by the sum of the capacities of its 2^m
component strings. It suffices to sum the independence weights on those
strings to get this hypothesis. -/
theorem union_upper (i j k : ι)
    (slices : ∀ z y, 0 < y → y < (2 : ℝ) ^ G.F (z + e k) →
       ∃ m : ℕ, 0 < m ∧ y ^ m ≤
        ∑ v : Fin m → Bool, (2 : ℝ) ^ G.F (m • z + ∑ c, e (if v c then i else j))) :
    A.value k ≤ A.value i + A.value j := by
  have hb (a : ι) : Tendsto (fun n => (2 : ℝ) ^ (G.step (A.z n - e a) a))
      atTop (𝓝 (A.value a)) :=
    tendsto_const_nhds.rpow (A.backward a) (.inl (by norm_num))
  apply le_of_tendsto_of_tendsto' (A.value_tendsto k) ((hb i).add (hb j))
  intro n
  let z := A.z n
  let W (a : ι) := (2 : ℝ) ^ G.step (z - e a) a
  let r := (2 : ℝ) ^ G.F z
  change (2 : ℝ) ^ G.step z k ≤ W i + W j
  rw [step, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hw (a : ι) : 0 < W a := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_iff₀ hr, mul_comm]
  by_contra! h
  obtain ⟨y, hy, hyk⟩ := exists_between h
  have hp : 0 < r * (W i + W j) := mul_pos hr (add_pos (hw i) (hw j))
  obtain ⟨m, hm, hs⟩ := slices z y (hp.trans hy) hyk
  apply (pow_lt_pow_left₀ hy hp.le hm.ne').not_ge
  rw [mul_pow]
  let f (_ : Fin m) (a : Bool) := W (if a then i else j)
  have he : (W i + W j) ^ m = ∑ v : Fin m → Bool, ∏ c, f c (v c) := by
    rw [← Fintype.prod_sum f]
    simp [f]
  rw [he, mul_sum]
  refine hs.trans (sum_le_sum ?_)
  intro v _
  have hword := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (word_upper (G := G) z (A.positive n) (fun c => if v c then i else j))
  refine hword.trans_eq ?_
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm (m : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  let a := fun c => if v c then i else j
  change (2 : ℝ) ^ (∑ c, G.step (z - e (a c)) (a c)) = ∏ c, W (a c)
  induction (univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [sum_insert hc, prod_insert hc, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ih]

end Limit
end Growth
end Slopes
end Shannon
