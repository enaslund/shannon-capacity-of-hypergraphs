module

public import CompleteGraph.Uniform

@[expose] public section

/-!
# The optimal constant for three-petal sunflowers

Take the supremum in the extended reals, so that the identification and
convergence theorems need no finiteness hypothesis. We include a real
fixed-point theorem for every finite value of the constant.
-/

noncomputable section
namespace Shannon.Complete
open Filter Set

/-- The rates |A|^(1/r) of uniform families on arbitrary finite ground sets. -/
def uniformRates : Set EReal :=
  {x | ∃ (d r : ℕ), 0 < r ∧ ∃ (ι : Type) (f : Fintype ι) (A : ι → Set (Fin d)),
    SunflowerFree A ∧ (∀ i, (A i).ncard = r) ∧
    x = (↑((@Fintype.card ι f : ℝ) ^ (r⁻¹ : ℝ)) : EReal)}

/-- The least exponential base for uniform three-sunflower-free families. -/
def c₃ : EReal := sSup uniformRates

theorem c₃_le_iff {b : ℝ} (hb : 0 ≤ b) : c₃ ≤ (b : EReal) ↔ UniformBound b := by
  constructor
  · intro h d r hr ι f A hA hu
    have hx : (↑((Fintype.card ι : ℝ) ^ (r⁻¹ : ℝ)) : EReal) ≤ c₃ :=
      le_sSup ⟨d,r,hr,ι,f,A,hA,hu,rfl⟩
    have ht := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (EReal.coe_le_coe_iff.mp (hx.trans h)) r
    rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hr.ne'] at ht
  · intro h
    apply sSup_le
    rintro x ⟨d,r,hr,ι,f,A,hA,hu,rfl⟩
    apply EReal.coe_le_coe
    apply le_of_pow_le_pow_left₀ hr.ne' hb
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hr.ne']
    exact h hr A hA hu

theorem one_le_c₃ : (↑(1:ℝ) : EReal) ≤ c₃ := by
  apply le_sSup
  refine ⟨1,1,by decide,Unit,inferInstance,fun _ => Set.univ,?_,?_,?_⟩
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  · simp
  · simp

theorem k_le_c₃ (n : ℕ) [NeZero n] : (k n : EReal) ≤ c₃ := by
  generalize hc : c₃ = c
  induction c using EReal.rec with
  | bot => exact ((EReal.bot_lt_coe _).not_ge (one_le_c₃.trans_eq hc)).elim
  | top => exact le_top
  | coe b =>
    have hb := zero_le_one.trans (EReal.coe_le_coe_iff.mp (one_le_c₃.trans_eq hc))
    exact EReal.coe_le_coe (UniformBound.le ((c₃_le_iff hb).mp hc.le) hb n)

/-- Iterating any binary lower bound between 1 and the complete
capacity suffices to reach the optimal base in the limit. -/
theorem c₃_eq_of_step {u : ℕ → ℝ}
    (one : ∀ n : ℕ, [NeZero n] → 1 ≤ u n)
    (step : ∀ n : ℕ, [NeZero n] → F (u n) ≤ u (n+1))
    (upper : ∀ n : ℕ, [NeZero n] → u n ≤ k n) :
    c₃ = ⨆ n : ℕ, (u (n+1) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun n =>
    (EReal.coe_le_coe (upper (n+1))).trans (k_le_c₃ _))
  generalize he : (⨆ n : ℕ, (u (n+1) : EReal)) = c
  have hu (n : ℕ) : (u (n+1) : EReal) ≤ c := (le_iSup (fun n => (u (n+1) : EReal)) n).trans_eq he
  induction c using EReal.rec with
  | bot => exact ((EReal.bot_lt_coe _).not_ge (hu 0)).elim
  | top => exact le_top
  | coe b =>
    have hb := (zero_le_one.trans (one 1)).trans (EReal.coe_le_coe_iff.mp (hu 0))
    apply (c₃_le_iff hb).mpr
    apply uniform_of_fixed
    apply fixed_of_iteration one step
    intro n hn
    cases n with
    | zero => exact (hn.out rfl).elim
    | succ n => exact EReal.coe_le_coe_iff.mp (hu n)

/-- Equality of the two suprema, indexed here by all positive alphabet sizes. -/
theorem c₃_eq : c₃ = ⨆ n : ℕ, (k (n+1) : EReal) :=
  c₃_eq_of_step one_le_k F_step fun _ _ => le_rfl

/-- Complete hypergraph capacities converge to the optimal uniform base. -/
theorem tendsto_k : Tendsto (fun n => (k n : EReal)) atTop (nhds c₃) := by
  rw [c₃_eq]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n =>
    EReal.coe_le_coe (k_mono_step (n+1)))

theorem fixed_iff_c₃_le {b : ℝ} (hb : 0 ≤ b) : F b = b ↔ c₃ ≤ (b : EReal) :=
  (fixed_iff hb).trans (c₃_le_iff hb).symm

theorem least_fixed {b : ℝ} (hc : c₃ = (b : EReal)) : IsLeast {x | F x = x} b := by
  have hb := zero_le_one.trans (EReal.coe_le_coe_iff.mp (one_le_c₃.trans_eq hc))
  refine ⟨(fixed_iff_c₃_le hb).mpr hc.le, ?_⟩
  intro a ha
  change F a = a at ha
  have ha₀ := zero_le_one.trans ((one_le_F a).trans_eq ha)
  exact EReal.coe_le_coe_iff.mp (hc.ge.trans ((fixed_iff_c₃_le ha₀).mp ha))

end Shannon.Complete
