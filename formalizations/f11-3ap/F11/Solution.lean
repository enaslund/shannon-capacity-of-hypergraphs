module

public import F11.Apply
public import Shannon.RateLimit
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card

/-!
# Progression-free sets over 𝔽₁₁

The code sizes agree with the sizes of ordinary progression-free sets
at every length. This identifies the two definitions of the growth rate.
-/

@[expose] public section
namespace Shannon

/-- All sizes of progression-free subsets of 𝔽₁₁ⁿ. -/
def f11Sizes (n : ℕ) : Set ℕ :=
  {k | ∃ s : Set (Fin n → ZMod 11), ThreeAPFree s ∧ k = s.ncard}

lemma f11Sizes_eq (n : ℕ) : f11Sizes n = codeSizes P11 n := by
  classical
  ext k
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨s,inferInstance,Subtype.val,?_,by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]⟩
    intro x y z h
    have e : x.val + z.val = y.val + y.val := funext h
    exact ⟨Subtype.ext (hs x.property y.property z.property e),
      Subtype.ext (hs z.property y.property x.property ((add_comm _ _).trans e)).symm⟩
  · rintro ⟨ι,f,w,hw,rfl⟩
    refine ⟨Set.range w,?_,?_⟩
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ h
      exact congrArg w (hw i j k (fun t => congrFun h t)).1
    · rw [Set.ncard_range_of_injective (hw.injective (fun _ => rfl)),Nat.card_eq_fintype_card]

/-- A strict lower bound for the exponential growth rate in 𝔽₁₁ⁿ. -/
theorem f11_record : 6.721941038178462830506515669704 < capacity P11 :=
  F11.Flow.decimal.symm ▸ F11.Flow.capacity_gt_q

/-- The largest progression-free set gives the same rate in the limit. -/
theorem f11_rate_tendsto :
    Filter.Tendsto (fun n => (↑(sSup (f11Sizes n)) : ℝ) ^ (n⁻¹ : ℝ))
      Filter.atTop (nhds (capacity P11)) := by
  simp_rw [f11Sizes_eq]
  exact code_rate_tendsto (fun _ => rfl)

/-- All sufficiently large dimensions admit sets of this size with
no nonconstant three-term arithmetic progression. -/
theorem large_f11_three_ap_free :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : Set (Fin n → ZMod 11),
      ThreeAPFree s ∧ (6.721941038178462830506515669704 : ℝ) ^ n < s.ncard := by
  apply (eventually_large_codes (by norm_num) f11_record).mono
  rintro n ⟨ι,f,w,hw,hsize⟩
  have h : Fintype.card ι ∈ codeSizes P11 n := ⟨ι,f,w,hw,rfl⟩
  rw [← f11Sizes_eq] at h
  obtain ⟨s,hs,e⟩ := h
  exact ⟨s,hs,by rwa [← e]⟩

end Shannon
