module

public import CompleteGraph.Alphabet

@[expose] public section

/-!
# Intrinsic descriptions of the weighted quantities

The auxiliary valuations can be eliminated from every statement. The
two weighted capacities are ordinary suprema of roots of code masses,
also when some letter weights vanish.
-/

noncomputable section
namespace Shannon.Complete
open Tensor

/-- A word has the product of its letter weights. A code has the sum
of its word weights. Take all positive lengths and all finite codes. -/
def massRates {α : Type} (H : Weak α) (w : α → ℝ) : Set ℝ :=
  {r | ∃ d : ℕ, 0 < d ∧ ∃ (ι : Type) (_f : Fintype ι) (v : ι → Fin d → α),
    IsCode H v ∧ r = (∑ i, ∏ j, w (v i j)) ^ (d⁻¹ : ℝ)}

def massCapacity {α : Type} (H : Weak α) (w : α → ℝ) : ℝ := sSup (massRates H w)

variable {α : Type}

theorem one_letter (H : Weak α) (w : α → ℝ) (a : α) : w a ∈ massRates H w := by
  refine ⟨1,by decide,Unit,inferInstance,fun _ _ => a,?_,?_⟩
  · exact fun _ _ _ _ => ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  · simp

theorem theta_eq_mass (g : Graph) :
    theta g = massCapacity g.val.H (fun i => (g.val.mass i : ℝ)) := by
  let w := fun i => (g.val.mass i : ℝ)
  have lub : IsLUB (massRates g.val.H w) (theta g) := by
    constructor
    · rintro _ ⟨d,hd,ι,f,v,hv,rfl⟩
      apply le_of_pow_le_pow_left₀ hd.ne' (theta_pos g).le
      have hn : 0 ≤ ∑ i, ∏ j, w (v i j) := by
        exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _
      rw [Real.rpow_inv_natCast_pow hn hd.ne']
      exact (global_exists g).some.code_bound g hd v hv
    · intro a ha
      obtain ⟨x,hx⟩ := g.property
      have h : 0 < w x := by exact_mod_cast hx
      refine theta_le_of_bound g (h.trans_le (ha (one_letter _ _ x))) ?_
      intro d hd ι f v hv
      have hrate := ha (show (∑ i, ∏ j, w (v i j)) ^ (d⁻¹ : ℝ) ∈ massRates g.val.H w
        from ⟨d,hd,ι,f,v,hv,rfl⟩)
      have hn : 0 ≤ ∑ i, ∏ j, w (v i j) := by
        exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _
      have hp := pow_le_pow_left₀ (Real.rpow_nonneg hn _) hrate d
      rwa [Real.rpow_inv_natCast_pow hn hd.ne'] at hp
  exact (lub.csSup_eq ⟨_,one_letter _ _ g.property.choose⟩).symm

theorem F_eq_mass {t : ℝ} (ht : 0 ≤ t) : F t = massCapacity S2 ![t,1] := by
  rw [F,theta_eq_mass]
  have e : (fun i : Fin 2 => ((Binary.sun t).val.mass i : ℝ)) = ![t,1] := by
    funext i
    fin_cases i <;> simp [Binary.sun,Weighted.sun,Real.coe_toNNReal _ ht]
  exact congrArg (massCapacity S2) e

theorem mass_zero (H : Weak α) : massCapacity H (fun _ => 0) = 0 := by
  have e : massRates H (fun _ => 0) = {0} := by
    ext r
    constructor
    · rintro ⟨d,hd,ι,f,v,_,rfl⟩
      have : NeZero d := ⟨hd.ne'⟩
      simp [zero_pow hd.ne',Real.zero_rpow (show (d⁻¹ : ℝ) ≠ 0 by positivity)]
    · rintro (rfl : r = 0)
      refine ⟨1,by decide,Empty,inferInstance,(fun i : Empty => nomatch i),?_,?_⟩
      · intro i; exact nomatch i
      · simp
  rw [massCapacity,e,csSup_singleton]

theorem kWeighted_eq_mass {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    kWeighted w = massCapacity (K n) w := by
  by_cases h : ∃ i, 0 < w i
  · rw [weighted_eq h,theta_eq_mass]
    change massCapacity (K n) (fun i => ((w i).toNNReal : ℝ)) = _
    simp_rw [Real.coe_toNNReal _ (hw _)]
  · have e : w = fun _ => 0 := funext fun i =>
      le_antisymm (not_lt.mp (fun hi => h ⟨i,hi⟩)) (hw i)
    rw [weighted_zero h,e,mass_zero]

end Shannon.Complete
