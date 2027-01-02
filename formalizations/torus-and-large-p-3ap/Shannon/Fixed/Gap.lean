module

public import Shannon.Fixed.Sorting
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Strict loss on doubling the alphabet

An independent low bit would add half a unit to the mean. The
required mean increases by only one third after scaling. Strictness
in the entropy comparison therefore gives a gap at every fixed size.
-/

namespace Shannon.Dyad.Peak
open Finset Real Filter Topology
noncomputable section

variable {m : ℕ} (P : Peak m)

lemma gap (Q : Peak (m*2)) : Q.K < 2 * P.K := by
  let f : Fin m × Fin 2 ≃ Fin (m*2) := finProdFinEquiv
  let v := fun i : Fin (m*2) => P.p (f.symm i).1 / 2
  have hv (i : Fin m) (a : Fin 2) : v (f (i,a)) = P.p i / 2 := by simp [v]
  refine Q.strict (v := v) (fun i => div_pos (P.pos (f.symm i).1) (by norm_num)) ?_
    (mul_pos (by norm_num) P.positive) ?_ ?_
  · rw [← Equiv.sum_comp f,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,hv,add_halves,P.total]
  · intro e
    have h : e.a.val/2 + e.b.val/2 + e.c.val/2 ≤ m-1 := by have := e.total; omega
    have g := P.down e.a.divNat e.b.divNat e.c.divNat h
    have hf (i : Fin (m*2)) : 2 * P.K * v i = P.W (f.symm i).1 := by unfold v W; ring
    rw [hf,hf,hf]; exact g
  · intro he
    have a := Q.mean
    rw [he,← Equiv.sum_comp f,Fintype.sum_prod_type] at a
    have eq (i : Fin m) :
        ∑ j : Fin 2, v (f (i,j)) * ((f (i,j)).val:ℝ) =
          P.p i * (i.val:ℝ) * 2 + P.p i * (1/2) := by
      rw [Fin.sum_univ_two,hv,hv]
      change P.p i / 2 * ((0 + 2 * i.val : ℕ):ℝ) +
        P.p i / 2 * ((1 + 2 * i.val : ℕ):ℝ) = _
      push_cast
      ring
    simp only [eq,sum_add_distrib,← sum_mul,P.total,P.mean] at a
    push_cast at a
    linarith

/-- A small positive exponential tilt has total mass below one. -/
lemma tilt {R : ℝ} (hr : 0 < R) (hu : R < P.K) :
    ∃ t : ℝ, 0 < t ∧ ∑ i, P.p i * exp (t * (log (P.p i) + log R)) < 1 := by
  let L i := log (P.p i) + log R
  let F := fun t : ℝ => ∑ i, P.p i * exp (t * L i)
  have h : HasDerivAt F (-P.H + log R) 0 := by
    have e : ∑ i, P.p i * L i = -P.H + log R := by
      simp only [L,mul_add,sum_add_distrib,P.sum_log,← sum_mul,P.total,one_mul]
    rw [← e]
    refine HasDerivAt.fun_sum (A := fun i t => P.p i * exp (t * L i)) ?_
    intro i _
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (L i)).exp.const_mul (P.p i))
  have hn : -P.H + log R < 0 := by
    have := log_lt_log hr hu
    rw [K,log_exp] at this
    linarith
  have h' := (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  obtain ⟨t,ht,g⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (h'.eventually (gt_mem_nhds hn))).exists
  have hp : 0 < t := ht
  rw [zero_add,smul_eq_mul] at g
  have he : F 0 = 1 := by simp [F,P.total]
  refine ⟨t,hp,show F t < 1 from ?_⟩
  by_contra! e
  exact g.not_ge (mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr (he.le.trans e)))

end
end Shannon.Dyad.Peak
