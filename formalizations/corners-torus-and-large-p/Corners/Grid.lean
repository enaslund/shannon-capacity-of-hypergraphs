module

public import Corners.Height
public import Corners.Growth
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.FieldSimp

/-!
# From tori to finite grids

We average a common translate of the whole grid. The separation and
averaging arguments adapt TorusNote.Finite and Shannon.Torus (Apache-2.0).
-/

@[expose] public section
noncomputable section
namespace Corners
open MeasureTheory Set Filter Topology

variable {p d q : ℕ} {S : Block d}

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

variable [NeZero p]

def gridHom (p d : ℕ) [NeZero p] : Space p d →+ Torus d where
  toFun x i := ZMod.toAddCircle (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

instance prodAdd (d : ℕ) : MeasurableAdd₂ (Torus d × Torus d) :=
  ⟨((measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_fst.snd.add measurable_snd.snd))⟩

lemma grid_cancel (hc : q.Coprime p) {t : Space p d}
    (he : ‖q • gridHom p d t‖ < 1/(p:ℝ)) : t = 0 := by
  have hp := NeZero.pos p
  ext i
  have hi := (pi_norm_lt_iff (by positivity : (0:ℝ) < 1/(p:ℝ))).mp he i
  change ‖q • ZMod.toAddCircle (t i)‖ < _ at hi
  rw [← map_nsmul] at hi
  have hz := torsion_separation (p := p) (by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]) hi
  rw [map_eq_zero_iff _ (ZMod.toAddCircle_injective p),nsmul_eq_mul] at hz
  exact ((ZMod.isUnit_iff_coprime q p).mpr hc).mul_right_inj.mp (hz.trans (mul_zero _).symm)

theorem group_count {G : Type*} [AddCommGroup G] [Fintype G] (g : G →+ Torus d) (hS : MeasurableSet S)
    (hs : ∀ x y : Torus d, ∀ t : G, (x,y) ∈ S → (x+g t,y) ∈ S → (x,y+g t) ∈ S → t = 0) :
    (Fintype.card G:ℝ) ^ 2 * volume.real S ≤ groupR G := by
  classical
  let f := S.indicator (1 : Torus d × Torus d → ℝ)
  have hf : Integrable f := (integrable_const (1 : ℝ)).indicator hS
  let u := Prod.map g g
  have h (x : G × G) (_ : x ∈ Finset.univ) := hf.comp_add_left (u x)
  obtain ⟨a,ha⟩ := exists_integral_le (integrable_finsetSum _ h)
  rw [integral_finsetSum _ h] at ha
  simp_rw [integral_add_left_eq_self] at ha
  have ff : (∫ z, f z) = volume.real S := integral_indicator_one hS
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← sq, ff] at ha
  let s := Finset.univ.filter (fun z => u z + a ∈ S)
  apply ha.trans
  refine le_trans ?_ (Nat.cast_le.mpr (le_groupR (s := s) ?_))
  · unfold s
    rw [Finset.card_filter,Nat.cast_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro z _
    change S.indicator 1 (u z + a) = _
    by_cases hz : u z + a ∈ S <;> simp [hz]
  · rintro x y x' y' ⟨h₀,h₂,h₁,e⟩
    have H {z} (hz : z ∈ s) : (g z.1 + a.1,g z.2 + a.2) ∈ S :=
      (Finset.mem_filter.mp hz).2
    have he : y' - y = x' - x := by
      rw [sub_eq_sub_iff_add_eq_add]; rwa [add_comm y' x]
    refine (sub_eq_zero.mp (hs (g x + a.1) (g y + a.2) (x'-x) (H (z := (x,y)) h₀) ?_ ?_)).symm
    · rw [map_sub, show g x + a.1 + (g x' - g x) = g x' + a.1 by abel]
      exact H (z := (x',y)) h₁
    · rw [← he,map_sub, show g y + a.2 + (g y' - g y) = g y' + a.2 by abel]
      exact H (z := (x,y')) h₂

theorem grid_count (hS : MeasurableSet S)
    (hs : ∀ x y : Torus d, ∀ t : Space p d,
      (x,y) ∈ S → (x+gridHom p d t,y) ∈ S → (x,y+gridHom p d t) ∈ S → t = 0) :
    (p:ℝ) ^ (2*d) * volume.real S ≤ r p d := by
  have t := group_count (gridHom p d) hS hs
  rw [card_space,Nat.cast_pow,← pow_mul,Nat.mul_comm d] at t
  exact t

theorem Small.count (hs : Small q (1/(p:ℝ)) S) (hS : MeasurableSet S) (hc : q.Coprime p) :
    (p:ℝ) ^ (2*d) * volume.real S ≤ r p d := by
  apply grid_count hS
  exact fun x y t h₀ h₁ h₂ => grid_cancel hc (hs x y _ h₀ h₁ h₂)

/-- The finite-dimensional inequality before taking any limits. -/
theorem finite_grid (hS : MeasurableSet S) (h : Steps q S) (hc : q.Coprime p) (k : ℕ) :
    (p:ℝ)^(2*(k*d)) * volume.real S ^ k / (1 + (↑(k*d):ℝ) * (p:ℝ)^2) ≤ r p (k*d) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  obtain ⟨K,_,hm,hb,hs⟩ := (h.height.tensor k).shell (tensor_measurable k hS)
    (by positivity) (by positivity : 0 < 1 / (p:ℝ))
  rw [tensor_volume k hS, one_div, inv_pow, div_inv_eq_mul, ← Nat.cast_mul] at hb
  apply le_trans _ (hs.count hm hc)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).mpr hb) (by positivity)

end Corners
