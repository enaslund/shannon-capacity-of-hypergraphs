module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Unweighted capacity and a uniform quotient

A weak ternary relation includes the diagonal. We use the supremum
formulation of capacity, so a finite code gives a lower bound without a
limit argument. In a uniform quotient each letter of an outer code can
be replaced independently by any one of the same number of inner words.
-/

namespace Shannon

abbrev Weak (α : Type) := α → α → α → Prop

variable {α β ι : Type} {H : Weak α} {Q : Weak β} {n b k : ℕ}

/-- The only weak triples of indexed words have all three indices equal.
For a relation containing every diagonal, this also ensures injectivity. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j l, (∀ c, H (w i c) (w j c) (w l c)) → i = j ∧ j = l

theorem IsCode.injective {w : ι → Fin n → α} (hw : IsCode H w)
    (diag : ∀ a, H a a a) : Function.Injective w := by
  intro i j hij
  exact (hw i j j (by rw [hij]; exact fun _ => diag _)).1

/-- All rates of codes of strictly positive length on this alphabet. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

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

/-- An outer letter specifies a length-`b` block of `k` independent words.
Every weak triple of inner words must project to a weak outer triple. -/
structure UniformQuotient (H : Weak α) (Q : Weak β) (b k : ℕ) where
  block : β → Fin k → Fin b → α
  projects : ∀ i j l u v z,
    (∀ t, H (block i u t) (block j v t) (block l z t)) → Q i j l
  independent : ∀ i, IsCode H (block i)

namespace UniformQuotient

variable (e : UniformQuotient H Q b k)

/-- Choose an inner word independently for each coordinate of the outer word. -/
def lift (w : ι → Fin n → β) (i : ι × (Fin n → Fin k)) (s : Fin (n * b)) : α :=
  let ct := finProdFinEquiv.symm s
  e.block (w i.1 ct.1) (i.2 ct.1) ct.2

theorem lift_isCode {w : ι → Fin n → β} (hw : IsCode Q w) :
    IsCode H (e.lift w) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ ⟨l,z⟩ h
  have h' : ∀ c t, H (e.block (w i c) (u c) t)
      (e.block (w j c) (v c) t) (e.block (w l c) (z c) t) := by
    intro c t
    simpa [lift] using h (finProdFinEquiv (c,t))
  obtain ⟨rfl, rfl⟩ := hw i j l fun c => e.projects _ _ _ _ _ _ (h' c)
  have aux := fun c => e.independent (w i c) (u c) (v c) (z c) (h' c)
  exact ⟨Prod.ext rfl (funext fun c => (aux c).1), Prod.ext rfl (funext fun c => (aux c).2)⟩

include e in
/-- A uniform quotient proves a capacity inequality at every outer length.
The alphabet of the outer graph need only be nonempty. -/
theorem capacity_bound [Fintype α] [Nonempty α] [Nonempty β]
    (diag : ∀ a, H a a a) (hb : 0 < b) (hk : 0 < k) :
    k * capacity Q ≤ capacity H ^ b := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hH := le_trans zero_le_one (one_le_capacity diag)
  apply (le_div_iff₀' hp).mp
  apply capacity_le (div_nonneg (pow_nonneg hH _) hp.le)
  intro n hn ι f w hw
  have h := (e.lift_isCode hw).card_le_capacity_pow diag (Nat.mul_pos hn hb)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.mul_comm n b, pow_mul] at h
  rw [div_pow, le_div_iff₀ (pow_pos hp _)]
  exact h

end UniformQuotient

/-- The capset weak relation on the additive group of order three. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0

theorem C3_diag : ∀ a, C3 a a a := by unfold C3; decide

/-- Admissible relation. A triple with a zero is weak precisely when
the other two symbols coincide. All-positive triples are weak. -/
def Ak (k : ℕ) : Weak (Fin (k+1)) := fun a b c =>
  (a = b ∧ b = c) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)

theorem Ak_diag (k : ℕ) : ∀ a, Ak k a a a := fun _ => .inl ⟨rfl,rfl⟩

/-- In an admissible code, two equal zero supports force equal indices. -/
theorem IsCode.zeroSupport_injective {w : ι → Fin n → Fin (k+1)}
    (hw : IsCode (Ak k) w) :
    Function.Injective (fun i c => decide (w i c = 0)) := by
  intro i j eq
  refine (hw i j j ?_).1
  intro c
  have hc : w i c = 0 ↔ w j c = 0 := by simpa using congrFun eq c
  by_cases hi : w i c = 0
  · exact .inr (.inr (.inl ⟨hi,rfl⟩))
  · exact .inr (.inl ⟨hi, hc.not.mp hi, hc.not.mp hi⟩)

/-- The upper half of the admissible capacity theorem, for every k. -/
theorem capacity_Ak_le_two (k : ℕ) : capacity (Ak k) ≤ 2 := by
  apply capacity_le (by norm_num)
  intro n hn ι f w hw
  have h := Fintype.card_le_of_injective _ hw.zeroSupport_injective
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact_mod_cast h

end Shannon
