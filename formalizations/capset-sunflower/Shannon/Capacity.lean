module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Codes and Shannon capacity

Words are independent if every coordinatewise weak triple is constant.
Taking a supremum over finite codes lets a single construction give a lower
bound. The converse estimate `IsCode.card_le_capacity_pow` controls the
size of every code of positive length.
-/

namespace Shannon

/-- A ternary relation on letters. We state the diagonal hypothesis where it is used. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {H : Weak α} {n : ℕ}

/-- The only weak triples of indexed words have all three indices equal.
For a relation containing every diagonal, this also ensures injectivity. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j k, (∀ t, H (w i t) (w j t) (w k t)) → i = j ∧ j = k

theorem IsCode.injective {w : ι → Fin n → α} (hw : IsCode H w)
    (diag : ∀ a, H a a a) : Function.Injective w := by
  intro i j hij
  exact (hw i j j (by rw [hij]; exact fun _ => diag _)).1

/-- A code of length n > 0 and size M contributes the rate M^(1/n). -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ)}

/-- Shannon capacity is the supremum of the rates of all finite codes. -/
noncomputable def capacity (H : Weak α) : ℝ := sSup (rates H)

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

/-- A common exponential upper bound on every finite code bounds capacity. -/
theorem capacity_le [Nonempty α] {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ (n : ℕ), 0 < n → ∀ (ι : Type) [Fintype ι] (w : ι → Fin n → α),
      IsCode H w → (Fintype.card ι : ℝ) ≤ x ^ n) :
    capacity H ≤ x := by
  apply csSup_le ⟨1, one_mem_rates H⟩
  rintro r ⟨n, hn, ι, f, w, hw, rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' hx
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne']
  exact h n hn ι w hw

/-- In characteristic three, a + b + c = 0 is equivalent to a + c = 2b. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0

theorem C3_diag : ∀ a, C3 a a a := by unfold C3; decide

/-- Admissible relation. A triple with a zero is weak precisely when
the other two symbols coincide. All-positive triples are weak. -/
def Ak (k : ℕ) : Weak (Fin (k + 1)) := fun a b c =>
  (a = b ∧ b = c) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)

theorem Ak_diag (k : ℕ) : ∀ a, Ak k a a a := fun _ => .inl ⟨rfl, rfl⟩

end Shannon
