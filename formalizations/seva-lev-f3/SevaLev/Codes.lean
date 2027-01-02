module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Codes and Shannon capacity

Words are independent if every coordinatewise weak triple is constant.
Taking a supremum over finite codes lets a single construction give a lower
bound. The converse estimate `IsCode.card_le_capacity_pow` controls the
size of every code of positive length.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lev

/-- A ternary relation on the letters of a word. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {H : Weak α} {n : ℕ}

/-- Repeated indices are allowed in the test. For a relation containing
the diagonal, the test implies that the indexing is injective. -/
def IsCode {T : Type} (H : Weak α) (w : ι → T → α) : Prop :=
  ∀ i j k, (∀ t, H (w i t) (w j t) (w k t)) → i = j ∧ j = k

/-- Rates of finite codes in arbitrary positive dimension. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ)}

/-- The supremum of these rates is the Shannon capacity. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- A zero sum in the field of order three. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0

/-- The binary sunflower relation excludes exactly two ones. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2

/-- A constant or a positively oriented progression. The roles of the
three letters stay fixed when taking powers of this relation. -/
def L3 : Weak (Fin 3) := fun a b c => b - a = c - b ∧ (b - a = 0 ∨ b - a = 1)

/-- A subset of the vector space with no nonconstant progression of binary step. -/
def LevFree {n : ℕ} (s : Set (Fin n → ZMod 3)) : Prop :=
  ∀ x d : Fin n → ZMod 3, (∀ i, d i = 0 ∨ d i = 1) →
    x ∈ s → x + d ∈ s → x + d + d ∈ s → d = 0

/-- Largest size of a set with no nonconstant binary-step progression. -/
def levNumber (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Set (Fin n → ZMod 3), LevFree s ∧ k = s.ncard}

/-- Largest size of a cap in dimension n. -/
def capNumber (n : ℕ) : ℕ :=
  addRothNumber (Finset.univ : Finset (Fin n → ZMod 3))

/-- A weighted code has the sum of the product weights of its words.
We use this definition for nonnegative letter weights. -/
def weightedRates {α : Type} (H : Weak α) (u : α → ℝ) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (∑ i, ∏ j, u (w i j)) ^ (n⁻¹ : ℝ)}

/-- The supremum of the nth roots of weighted code sizes. -/
def weightedCapacity {α : Type} (H : Weak α) (u : α → ℝ) : ℝ :=
  sSup (weightedRates H u)

/-- Weighted binary sunflower capacity. The doubled letter has weight x. -/
def sunflower (x y : ℝ) : ℝ := weightedCapacity S2 ![x,y]

theorem IsCode.injective {T : Type} {w : ι → T → α} (hw : IsCode H w)
    (diag : ∀ a, H a a a) : Function.Injective w := by
  intro i j hij
  exact (hw i j j (by rw [hij]; exact fun _ => diag _)).1

theorem one_mem_rates [Nonempty α] (H : Weak α) : (1 : ℝ) ∈ rates H := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨1, by decide, Fin 1, inferInstance, fun _ _ => a, ?_, ?_⟩
  · exact fun _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · simp

theorem rates_bounded [Fintype α] (diag : ∀ a, H a a a) :
    BddAbove (rates H) := by
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro r ⟨n, hn, ι, f, w, hw, rfl⟩
  have hm := Fintype.card_le_of_injective w (hw.injective diag)
  rw [Fintype.card_fun, Fintype.card_fin] at hm
  apply le_of_pow_le_pow_left₀ hn.ne' (Nat.cast_nonneg _)
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne']
  exact_mod_cast hm

theorem one_le_capacity [Fintype α] [Nonempty α] (diag : ∀ a, H a a a) :
    1 ≤ capacity H :=
  le_csSup (rates_bounded diag) (one_mem_rates H)

theorem IsCode.card_le_capacity_pow [Fintype α] [Fintype ι] {w : ι → Fin n → α}
    (hw : IsCode H w) (diag : ∀ a, H a a a) (hn : 0 < n) :
    (Fintype.card ι : ℝ) ≤ capacity H ^ n := by
  have hr : (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ) ≤ capacity H :=
    le_csSup (rates_bounded diag) ⟨n, hn, ι, inferInstance, w, hw, rfl⟩
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr n
  rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne'] at h

theorem C3_diag : ∀ a, C3 a a a := by unfold C3; decide

/-- Cardinalities attained at length n. -/
def codeSizes (H : Weak α) (n : ℕ) : Set ℕ :=
  {k | ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α), IsCode H w ∧ k = @Fintype.card ι f}

/-- Maximum cardinality of a code in dimension n. -/
def maximumSize (H : Weak α) (n : ℕ) := sSup (codeSizes H n)

open Filter Topology
variable [Nonempty α] {m q : ℕ}

/-- Concatenate q independent choices of a codeword and pad to length n. -/
theorem IsCode.concatenate {w : ι → Fin m → α} (hw : IsCode H w) (h : q * m ≤ n) :
    ∃ v : (Fin q → ι) → Fin n → α, IsCode H v := by
  let e : Fin q × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let v (x : Fin q → ι) := Function.extend e (fun i => w (x i.1) i.2)
    (fun _ => Classical.arbitrary α)
  have read (x) (i) (j) : v x (e (i, j)) = w (x i) j := e.injective.extend_apply _ _ _
  refine ⟨v, ?_⟩
  intro x y z h
  have h' (i) := hw (x i) (y i) (z i) (fun j => by simpa only [read] using h (e (i, j)))
  exact ⟨funext fun i => (h' i).1, funext fun i => (h' i).2⟩

/-- A strict lower bound for capacity gives codes in every sufficiently large dimension. -/
theorem eventually_large_codes {b : ℝ} (hb : 1 ≤ b) (h : b < capacity H) :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
      IsCode H w ∧ b ^ n < (Fintype.card ι : ℝ) := by
  obtain ⟨_, ⟨m, hm, ι, f, w, hw, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup (s := rates H) ⟨1, one_mem_rates H⟩ h
  have hp : 0 < b := one_pos.trans_le hb
  have gain := pow_lt_pow_left₀ hr hp.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at gain
  have hg := (one_lt_div (pow_pos hp m)).mpr gain
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b ^ m) hg
  refine eventually_atTop.mpr ⟨k * m, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hw.concatenate (Nat.div_mul_le_self n m)
  refine ⟨_, inferInstance, v, hv, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hs := hk.trans_le (pow_le_pow_right₀ hg.le ((Nat.le_div_iff_mul_le hm).mpr hn))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hs
  apply lt_of_le_of_lt (pow_le_pow_right₀ hb (Nat.lt_mul_div_succ n hm).le)
  rwa [pow_mul, pow_succ']

/-- In characteristic three, x + y + z = 0 and x + z = 2y give the same test.
The indices of a codeword still have to be unique. -/
theorem isCode_iff_threeAPFree (w : ι → Fin n → ZMod 3) :
    IsCode C3 w ↔ Function.Injective w ∧ ThreeAPFree (Set.range w) := by
  have test : ∀ a b c : Fin 3, C3 a b c ↔ a + c = b + b := by unfold C3; decide
  refine ⟨fun h => ⟨h.injective C3_diag, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ he
    exact congrArg w (h i j k fun t => (test _ _ _).2 (congrFun he t)).1
  · rintro ⟨inj, h⟩ i j k e
    have he : w i + w k = w j + w j := funext fun t => (test _ _ _).1 (e t)
    have hij := h ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ he
    rw [hij] at he
    exact ⟨inj hij, inj (add_left_cancel he.symm)⟩

end Shannon.Lev
