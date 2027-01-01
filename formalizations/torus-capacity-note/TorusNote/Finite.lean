module

public import TorusNote.Layer
public import Shannon.PrimeLimits
public import Shannon.Growth

@[expose] public section

/-!
## The finite grid and the limit along primes

The estimates use Mathlib's Roth numbers. We identify them with maximum
code sizes so the inner limit and the slice-rank bound use the same invariant.
-/

noncomputable section
namespace TorusNote
open Shannon MeasureTheory Filter
open scoped Topology

variable {n p q : ℕ}

/-- A lift of zero of absolute value strictly less than one vanishes. -/
lemma short_zero {r : ℝ} (e : (r : UnitAddCircle) = 0) (h : |r| < 1) : r = 0 := by
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp e
  rw [zsmul_eq_mul,mul_one] at hj
  rw [← hj] at h ⊢
  have hj' : |j| < 1 := by exact_mod_cast h
  rw [abs_lt] at hj'
  simp [show j = 0 by omega]

lemma torsion_separation [NeZero p] {u : UnitAddCircle}
    (he : p • u = 0) (hu : ‖u‖ < 1/(p:ℝ)) : u = 0 := by
  have hp := NeZero.pos p
  obtain ⟨r,rfl,hr⟩ := short_rep hu
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul] at he
  have hz := short_zero he (by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg p),mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hr)
  rw [(mul_eq_zero.mp hz).resolve_left (by positivity),AddCircle.coe_zero]

/-- The grid argument works for every modulus coprime to q. -/
lemma grid_free [NeZero p] {K : Set (Torus n)}
    (h : SmallSteps q (1/(p:ℝ)) K) (hc : q.Coprime p) (t : Torus n) :
    ThreeAPFree (grid (m := p) t ⁻¹' K) := by
  intro x hx y hy z hz e
  have hp := NeZero.pos p
  have hh := h hx hy hz (grid_ap t e)
  apply grid_cancel hc t
  rw [← sub_eq_zero, ← smul_sub]
  funext i
  apply torsion_separation (p := p) _ ((pi_norm_lt_iff (by positivity : 0 < 1/(p:ℝ))).mp hh i)
  simp only [Pi.smul_apply,Pi.sub_apply,grid,add_sub_add_right_eq_sub,← map_sub,
    ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

theorem finite_field_bound [NeZero p] {d : ℕ} {S : Set (Torus d)} (hd : 0 < d)
    (hS : MeasurableSet S) (h : Lifts q S) (hc : q.Coprime p) (k : ℕ) :
    ((p:ℝ) * rate S) ^ (k*d) / (1 + (↑(k*d):ℝ) * (p:ℝ)^2) ≤ r3Field p (k*d) := by
  have hp := NeZero.pos p
  obtain ⟨K,_,hm,hv,hs⟩ := layer hd hS h k (by positivity : 0 < 1/(p:ℝ))
  obtain ⟨t,s,ht,hb⟩ := sample_grid p hm
  have hr : ThreeAPFree (s : Set (Fin (k*d) → ZMod p)) := (grid_free hs hc t).mono
    (fun x hx => ht x hx)
  apply le_trans _ (hb.trans (Nat.cast_le.mpr (hr.le_addRothNumber (Finset.subset_univ _))))
  rw [mul_pow, mul_div_assoc]
  simp only [one_div,inv_pow,div_inv_eq_mul] at hv
  exact mul_le_mul_of_nonneg_left hv (by positivity)

lemma code_size_eq_r3 (p n : ℕ) [NeZero p] :
    sSup (codeSizes (P p) n) = r3Field p n := by
  classical
  have hmax : r3Field p n ∈ codeSizes (P p) n := by
    obtain ⟨s,_,hc,hs⟩ := addRothNumber_spec (Finset.univ : Finset (Fin n → ZMod p))
    refine ⟨s, inferInstance, Subtype.val, ?_, ?_⟩
    · intro i j k he
      have e : i.val + k.val = j.val + j.val := funext he
      have hij : i.val = j.val := hs i.property j.property k.property e
      rw [hij] at e
      exact ⟨Subtype.ext hij, Subtype.ext (add_left_cancel e).symm⟩
    · rw [Fintype.card_coe, hc]
      rfl
  have hub : ∀ a ∈ codeSizes (P p) n, a ≤ r3Field p n := by
    rintro _ ⟨ι,f,w,hw,rfl⟩
    let s := Finset.univ.image w
    have hs : (s : Set (Fin n → ZMod p)) = Set.range w := by simp [s]
    have ha : ThreeAPFree (s : Set (Fin n → ZMod p)) := hs.symm ▸ hw.threeAPFree
    have hb := ha.le_addRothNumber (Finset.subset_univ _)
    rw [show s.card = Fintype.card ι by
      rw [show s = _ from rfl, Finset.card_image_of_injective _ (hw.injective (P_diag p)),
        Finset.card_univ]] at hb
    exact hb
  exact le_antisymm (csSup_le ⟨_,hmax⟩ hub) (le_csSup ⟨_,hub⟩ hmax)

theorem field_growth (p : ℕ) [NeZero p] :
    Tendsto (fun n => (r3Field p n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity (P p))) := by
  simp_rw [← code_size_eq_r3]
  exact code_rate_tendsto (P_diag p)

theorem normalized_growth (p : ℕ) [NeZero p] :
    Tendsto (fun n => (r3Field p n : ℝ) ^ (n⁻¹ : ℝ) / p) atTop (𝓝 (normalized p)) :=
  (field_growth p).div_const p

/-- The inner limit is normalized_growth. This does not assume existence of the outer limit. -/
theorem prime_bounds :
    cT ≤ liminf normalized throughPrimes ∧ liminf normalized throughPrimes ≤ Jinf :=
  ⟨torus_le_liminf,prime_limits.1.trans prime_limits.2⟩

theorem Jinf_formula :
    Jinf = ⨅ s : Set.Ioi (0 : ℝ), Real.exp (s.val/3) * (1-Real.exp (-s.val)) / s.val := by
  let e : Set.Ioi (0:ℝ) ≃ Set.Ioi (0:ℝ) :=
    { toFun := fun z => ⟨3*z.val,mul_pos (by norm_num) z.property⟩
      invFun := fun s => ⟨s.val/3,div_pos s.property (by norm_num)⟩
      left_inv := fun z => Subtype.ext (by dsimp; ring)
      right_inv := fun z => Subtype.ext (by dsimp; ring) }
  rw [← Equiv.iInf_comp e]
  unfold Jinf
  congr 1
  ext z
  change JlimitTerm z.val = Real.exp (3*z.val/3) * (1-Real.exp (-(3*z.val))) / (3*z.val)
  rw [JlimitTerm, show 3*z.val/3 = z.val by ring, mul_sub,mul_one,← Real.exp_add]
  ring_nf

end TorusNote
