module

public import F5Lines.Quotient

/-!
# Unit weights and Shannon capacity

Every price bounds capacity from above. For any one unweighted target,
there is a choice of prices attaining its capacity.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset Filter Topology

variable {α ι : Type} [Fintype α] {n : ℕ}

def plain (R : FiveRel α) (d : ∀ x, R (fun _ => x)) : Box :=
  ⟨α, R, d, fun _ => 1, fun _ => zero_le_one⟩

variable {R : FiveRel α} (d : ∀ x, R (fun _ => x))

theorem size_le [Fintype ι] {w : ι → Fin n → α} (hw : IsCode R w)
    {r : ℝ} (h : ((plain R d).power n).Fits r) : (Fintype.card ι : ℝ) ≤ r := by
  simpa [plain, power, Box.pi] using h ι w hw

include d in
theorem rates_bdd : BddAbove (rates R) := by
  refine ⟨Fintype.card α, ?_⟩
  rintro _ ⟨n, hn, ι, _, w, hw, rfl⟩
  have hi : ((plain R d).power n).Indep w := hw
  have h := Fintype.card_le_of_injective w hi.injective
  rw [Fintype.card_fun, Fintype.card_fin] at h
  apply le_of_pow_le_pow_left₀ hn.ne' (Nat.cast_nonneg _)
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne']
  exact_mod_cast h

omit [Fintype α] in
theorem rate_one [Nonempty α] (R : FiveRel α) : (1 : ℝ) ∈ rates R := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨1, by decide, Unit, inferInstance, fun _ _ => a, fun _ _ _ _ => rfl, by simp⟩

theorem Price.capacity_le [Nonempty α] (V : Price) : capacity R ≤ V.v (plain R d) := by
  apply csSup_le ⟨1, rate_one R⟩
  rintro _ ⟨n, hn, ι, _, w, hw, rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' (V.nn _)
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne']
  exact size_le d hw ((V.fits _).mono (V.pow_upper _ _))

theorem attain [Nonempty α] : ∃ V : Price, V.v (plain R d) = capacity R := by
  have h (n : ℕ) : ((plain R d).power n).Fits (capacity R ^ n) := by
    intro ι _ w hw
    change ι → Fin n → α at w
    have hsize : (Fintype.card ι : ℝ) ≤ capacity R ^ n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · have hi := Fintype.card_le_of_injective w hw.injective
        simp only [Fintype.card_fun, Fintype.card_fin, pow_zero] at hi ⊢
        exact_mod_cast hi
      have hr : (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ) ≤ capacity R :=
        le_csSup (rates_bdd d) ⟨n, hn, ι, inferInstance, w, hw, rfl⟩
      have hb := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr n
      rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne'] at hb
    simpa [plain, power, Box.pi] using hsize
  obtain ⟨V, hV⟩ := Price.exists_le _ _ h
  exact ⟨V, le_antisymm hV (V.capacity_le d)⟩

abbrev F := ZMod 5

theorem zdiag (x : F) : Z (fun _ => x) := by
  simp [Z, nsmul_eq_mul, show (5 : F) = 0 by decide]

theorem pdiag (x : F) : P55 (fun _ => x) :=
  ⟨x, 0, fun _ => by simp⟩

abbrev zeroSum := plain Z zdiag
abbrev lines := plain P55 pdiag

end Shannon.Lines
