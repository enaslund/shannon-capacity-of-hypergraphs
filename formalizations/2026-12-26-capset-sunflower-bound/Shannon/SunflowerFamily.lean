module

public import Shannon.CodeRelations
public import Shannon.CodeGrowth
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Ordinary sunflower-free families

The antichain condition costs at most a factor n+1. Partition the family by
set size and apply the code bound on each uniform layer separately.
-/

namespace Shannon
open Filter
variable {ι : Type} {n : ℕ}

/-- A family of distinct sets without a three-petal sunflower. -/
def SunflowerFree (F : ι → Set (Fin n)) : Prop :=
  Function.Injective F ∧ ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
    ¬(F i ∩ F j = F j ∩ F k ∧ F j ∩ F k = F k ∩ F i)

theorem IsCode.sunflowerFree {w : ι → Fin n → Fin 2} (hw : IsCode S2 w) :
    SunflowerFree (fun i => ones (w i)) := by
  obtain ⟨a,g⟩ := (sunflower_iff w).mp hw
  exact ⟨fun i j e => a i j (le_of_eq e),g⟩

/-- The upper bound holds without any antichain assumption. -/
theorem SunflowerFree.card_le [Fintype ι] {F : ι → Set (Fin n)}
    (h : SunflowerFree F) (hn : 0 < n) :
    (Fintype.card ι : ℝ) ≤ (n+1 : ℝ) * capacity S2 ^ n := by
  classical
  let r (i : ι) : Fin (n+1) := ⟨(F i).ncard, Nat.lt_succ_of_le (by
    simpa using (F i).ncard_le_card)⟩
  have layer (d : Fin (n+1)) : (Fintype.card {i // r i = d} : ℝ) ≤ capacity S2 ^ n := by
    let w (i : {i // r i = d}) (t : Fin n) : Fin 2 := if t ∈ F i then 1 else 0
    have read (i) : ones (w i) = F i := by ext; simp [ones,w]
    suffices hw : IsCode S2 w from hw.card_le_capacity_pow (by unfold S2; decide) hn
    rw [sunflower_iff]
    simp only [read]
    refine ⟨fun i j hij => Subtype.ext (h.1 (Set.eq_of_subset_of_ncard_le hij ?_)),?_⟩
    · exact (congrArg Fin.val (j.property.trans i.property.symm)).le
    · exact fun i j k hij hjk hki => h.2 i j k (hij ∘ Subtype.ext) (hjk ∘ Subtype.ext)
        (hki ∘ Subtype.ext)
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv r).symm,Fintype.card_sigma,Nat.cast_sum]
  exact (Finset.sum_le_sum (fun d _ => layer d)).trans_eq (by simp)

/-- A strict bound supplies ordinary sunflower-free families in every large dimension. -/
theorem eventually_sunflower_free {b : ℝ} (hb : 1 ≤ b) (h : b < capacity S2) :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (f : Fintype ι) (F : ι → Set (Fin n)),
      SunflowerFree F ∧ b^n < (@Fintype.card ι f : ℝ) := by
  apply (eventually_large_codes hb h).mono
  rintro n ⟨ι,f,w,hw,hs⟩
  exact ⟨ι,f,_,hw.sunflowerFree,hs⟩

end Shannon
