module

public import Shannon.RateLimit
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! # Role-ordered progressions and sets -/

@[expose] public section
namespace Shannon
open Filter

/-- The role-ordered progression relation over the field of seven elements. -/
def P73 : Weak (ZMod 7) := fun x y z => x + z = y + y

theorem isCode_P73_iff {ι : Type} {n : ℕ} (w : ι → Fin n → ZMod 7) :
    IsCode P73 w ↔ Function.Injective w ∧ ThreeAPFree (Set.range w) := by
  refine ⟨fun h => ⟨h.injective (fun _ => rfl), ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ he
    exact congrArg w (h i j k fun t => congrFun he t).1
  · rintro ⟨inj, h⟩ i j k e
    have he : w i + w k = w j + w j := funext e
    have hij := h ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ he
    rw [hij] at he
    exact ⟨inj hij, inj (add_left_cancel he.symm)⟩

theorem eventually_large_P73 {b : ℝ} (hb : 1 ≤ b) (h : b < capacity P73) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 7),
      ThreeAPFree s ∧ b ^ n < s.ncard := by
  apply (eventually_large_codes hb h).mono
  rintro n ⟨ι, f, w, hw, hsize⟩
  obtain ⟨inj, free⟩ := (isCode_P73_iff w).mp hw
  refine ⟨Set.range w, free, ?_⟩
  rwa [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]

/-- Maximum size of a progression-free subset of 𝔽₇ⁿ. -/
noncomputable def r₇ (n : ℕ) :=
  sSup {k : ℕ | ∃ s : Set (Fin n → ZMod 7), ThreeAPFree s ∧ k = s.ncard}

/-- The capacity also equals the ordinary limit of n-th roots of the maxima. -/
theorem f7_threeAP_rate :
    Tendsto (fun n : ℕ => (r₇ n : ℝ) ^ (n⁻¹ : ℝ)) atTop (nhds (capacity P73)) := by
  classical
  have eq (n : ℕ) : r₇ n = sSup (codeSizes P73 n) := by
    unfold r₇
    congr 1
    ext k
    constructor
    · rintro ⟨s, hs, rfl⟩
      let w : s → Fin n → ZMod 7 := Subtype.val
      refine ⟨s, inferInstance, w, (isCode_P73_iff _).mpr ⟨Subtype.val_injective, ?_⟩, ?_⟩
      · simpa [w] using hs
      · rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq s).symm
    · rintro ⟨ι, f, w, hw, rfl⟩
      obtain ⟨inj, free⟩ := (isCode_P73_iff w).mp hw
      exact ⟨Set.range w, free, by rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]⟩
  simp_rw [eq]
  exact code_rate_tendsto (fun _ => rfl)

end Shannon
