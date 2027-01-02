module

public import Corners.Ball.Rate
public import Corners.Riesz.Sharp

/-! # Products remove the constant factor in the upper bound -/

public section
namespace Corners.Ball
open MeasureTheory Set Riesz

theorem supermul {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ballRatio d * ballRatio e ≤ ballRatio (d+e) := by
  let f (x : Vec (d+e)) : Vec d × Vec e :=
    (fun i => x (finSumFinEquiv (.inl i)),fun j => x (finSumFinEquiv (.inr j)))
  have h : MeasurePreserving f :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => ℝ)).comp
      (volume_preserving_arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume))
  let D := disk d 1
  let E := disk e 1
  let K := f ⁻¹' (D ×ˢ E)
  have g : Region (D ×ˢ E) := ball.prod ball
  have k : Region K := g.pre h
  have m : volume.real K = vol d 1 * vol e 1 :=
    (h.measureReal_preimage g.meas.nullMeasurableSet).trans (mass_prod _ _)
  have j : volume.real (sumsIn K K K) = J d 1 1 1 * J e 1 1 1 := by
    let S := sumsIn D D D ×ˢ sumsIn E E E
    let π (p : Vec d × Vec e) (q : Vec d × Vec e) := ((p.1,q.1),(p.2,q.2))
    have H : MeasurePreserving (fun z : Vec (d+e) × Vec (d+e) => π (f z.1) (f z.2)) :=
      (Axis.interlace volume volume volume volume).comp (h.prod h)
    have eq : sumsIn K K K = (fun z : Vec (d+e) × Vec (d+e) => π (f z.1) (f z.2)) ⁻¹' S := by
      ext z
      simp only [K,S,f,π,sumsIn,mem_ofPred_eq,mem_preimage,mem_prod]
      tauto
    rw [eq,H.measureReal_preimage (show Region S from jt.prod jt).meas.nullMeasurableSet]
    exact mass_prod _ _
  have a := sharp (Nat.add_pos_left hd e) k k k
  rw [mix_self measureReal_nonneg,m,j,mul_pow] at a
  have u := vol_pos hd (show (0:ℝ) < 1 by norm_num)
  have v := vol_pos he (show (0:ℝ) < 1 by norm_num)
  rw [ratio_eq d,ratio_eq e,div_mul_div_comm,div_le_iff₀ (by positivity)]
  exact a

lemma tail_bound (k : ℕ) {d : ℕ} (hd : 0 < d) (hk : 36 ≤ d+k) : ballRatio d ≤ beta^d := by
  induction k generalizing d with
  | zero =>
    have h : 6 ≤ Real.sqrt d :=
      Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hk)
    apply (ratio_bounds (d := d) (by omega)).2.trans
    rw [div_le_iff₀ (by positivity),mul_comm 6]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg beta_pos.le _)
  | succ k ih =>
    apply le_of_sq_le_sq _ (pow_nonneg beta_pos.le _)
    rw [sq,sq,← pow_add]
    exact (supermul hd hd).trans (ih (by omega) (by omega))

theorem bound {d : ℕ} (hd : 0 < d) : ballRatio d ≤ beta^d := tail_bound 36 hd (by omega)

end Corners.Ball
