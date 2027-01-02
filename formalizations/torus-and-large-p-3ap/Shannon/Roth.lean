module

public import Shannon.Growth

@[expose] public section

/-! # The extremal function for sets of vectors -/

namespace Shannon
open Filter Topology Finset
variable {m n : ℕ}

lemma code_of_free {s : Finset (Fin n → ZMod m)} (h : ThreeAPFree (s : Set (Fin n → ZMod m))) :
    IsCode (P m) (fun x : s => x.val) := by
  intro x y z e
  have he : x.val + z.val = y.val + y.val := funext e
  exact ⟨Subtype.ext (h x.2 y.2 z.2 he),Subtype.ext (h z.2 y.2 x.2 ((add_comm _ _).trans he)).symm⟩

variable (m) [NeZero m] (n)

lemma max_code_size :
    sSup (codeSizes (P m) n) = addRothNumber (univ : Finset (Fin n → ZMod m)) := by
  obtain ⟨s,_,hs,ht⟩ := addRothNumber_spec (univ : Finset (Fin n → ZMod m))
  have hu : addRothNumber (univ : Finset (Fin n → ZMod m)) ∈ codeSizes (P m) n :=
    ⟨s,inferInstance,_,code_of_free ht,by rw [Fintype.card_coe,hs]⟩
  have hb : ∀ k ∈ codeSizes (P m) n,
      k ≤ addRothNumber (univ : Finset (Fin n → ZMod m)) := by
    rintro _ ⟨ι,f,w,hw,rfl⟩
    let u := univ.image w
    have hp : ThreeAPFree (u : Set (Fin n → ZMod m)) := by
      simpa [u] using hw.threeAPFree
    simpa [u,card_image_of_injective _ (hw.injective (P_diag m))] using
      hp.le_addRothNumber (subset_univ u)
  exact le_antisymm (csSup_le ⟨_,hu⟩ hb) (le_csSup ⟨_,hb⟩ hu)

theorem roth_rate :
    Tendsto (fun n => (addRothNumber (univ : Finset (Fin n → ZMod m)) : ℝ) ^ (n⁻¹ : ℝ))
      atTop (𝓝 (capacity (P m))) := by
  simpa only [max_code_size] using code_rate_tendsto (P_diag m)

end Shannon
