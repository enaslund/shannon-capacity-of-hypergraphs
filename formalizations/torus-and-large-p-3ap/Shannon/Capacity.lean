module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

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

/-- Progressions in the cyclic group, with the middle role fixed. -/
def P (m : ℕ) : Weak (ZMod m) := fun x y z => x + z = y + y

/-- The restriction of the progression problem to a subset of one alphabet. -/
def induced {G : Type} [Add G] (s : Set G) : Weak s :=
  fun x y z => (x : G) + z.val = y.val + y.val

/-- Intervals may wrap around zero. -/
def arc (m n : ℕ) (a : ZMod m) : Set (ZMod m) :=
  Set.range fun i : Fin n => a + (i.val : ZMod m)

/-- Each nonempty finite subset has a point that is not the midpoint of
two distinct elements. The endpoint distinction matters on the torus. -/
def Reducible {G : Type} [Add G] (s : Set G) : Prop :=
  ∀ F : Finset G, ↑F ⊆ s → F.Nonempty →
    ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x + z = y + y → x = z

theorem P_diag (m : ℕ) (a : ZMod m) : P m a a a := rfl

end Shannon
