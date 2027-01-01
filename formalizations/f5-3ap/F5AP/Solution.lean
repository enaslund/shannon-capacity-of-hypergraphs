module

public import F5AP.Singleton
public import F5AP.Record

public section
namespace Shannon
open Filter Topology

/-- A strict lower bound for Θ(P₅,₃). -/
theorem f5_3ap_record :
    3.341473276251713614155991730449 < capacity P5 :=
  Five.Refined.Num.record

/-- The nth root of the largest progression-free set size tends to Θ(P₅,₃). -/
theorem f5_3ap_growth :
    Tendsto (fun n : ℕ => (addRothNumber (Finset.univ : Finset (Fin n → ZMod 5)) : ℝ) ^
      (n⁻¹ : ℝ)) atTop (𝓝 (capacity P5)) := by
  exact Five.growth id (fun _ => Finset.univ) (by simp)

/-- Progression-free subsets of 𝔽₅ⁿ in every sufficiently large dimension. -/
theorem large_f5_3ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 5), ThreeAPFree s ∧
      (3.341473276251713614155991730449 : ℝ) ^ n < s.ncard := by
  apply (Five.large (by norm_num) f5_3ap_record f5_3ap_growth).mono
  rintro n ⟨s,hs,_,hn⟩
  exact ⟨s,hs,hn⟩

/-- The bound from the separate 63-coordinate singleton construction. -/
theorem f5_singleton_bound :
    3.341140289256059186233246475504 < capacity P5 :=
  Five.Full.singleton_record

/-- A strict lower bound when every letter must be nonzero. -/
theorem f5_nonzero_record :
    3.303563351305440025333591073134649061540551 < capacity P5nz :=
  Five.Punctured.record

/-- The corresponding limit for the nonzero cube. -/
theorem f5_nonzero_growth :
    Tendsto (fun n : ℕ => (addRothNumber
      (Finset.univ.filter fun x : Fin n → ZMod 5 => ∀ i, x i ≠ 0) : ℝ) ^
      (n⁻¹ : ℝ)) atTop (𝓝 (capacity P5nz)) := by
  let : Nonempty {x : ZMod 5 // x ≠ 0} := ⟨1,by decide⟩
  apply Five.growth (Subtype.val : {x : ZMod 5 // x ≠ 0} → ZMod 5)
  intro n x
  simp

/-- Progression-free subsets of the punctured cube in all large dimensions. -/
theorem large_f5_nonzero_3ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 5), ThreeAPFree s ∧
      (∀ x ∈ s, ∀ i, x i ≠ 0) ∧
      (3.303563351305440025333591073134649061540551 : ℝ) ^ n < s.ncard := by
  apply (Five.large (by norm_num) f5_nonzero_record f5_nonzero_growth).mono
  rintro n ⟨s,hs,h,hn⟩
  exact ⟨s,hs,fun _ hx => (Finset.mem_filter.mp (h hx)).2,hn⟩

end Shannon
