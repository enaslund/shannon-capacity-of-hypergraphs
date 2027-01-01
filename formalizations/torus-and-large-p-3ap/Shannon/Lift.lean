module

public import Shannon.Sheets
public import Shannon.Angle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# A common dilation on a torus

A dilation q must lift every progression in a set to a progression of
fractional parts. Its energy gives an order on translated grids coprime
to q. The same energy will be sliced to obtain small steps.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Finset

def frac (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x).val

@[fun_prop] lemma measurable_frac : Measurable frac :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

lemma frac_range (x) : frac x ∈ Ico (0:ℝ) 1 := by
  simpa only [frac, zero_add] using (AddCircle.equivIco 1 0 x).property

@[simp] lemma coe_frac (x) : ((frac x : ℝ) : UnitAddCircle) = x := AddCircle.coe_equivIco

lemma frac_coe {x : ℝ} (h : x ∈ Ico (0:ℝ) 1) : frac (x : UnitAddCircle) = x := by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0) (by
    simpa only [zero_add] using (frac_range (x : UnitAddCircle))) (by simpa using h)).mp
  rw [coe_frac]

lemma norm_coe_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  have h := AddCircle.norm_le_half_period (p := (1:ℝ)) (x := (x : UnitAddCircle)) (by norm_num)
  rcases le_total (|(1:ℝ)|/2) |x| with e|e
  · exact h.trans e
  · exact ((AddCircle.norm_coe_eq_abs_iff (x := x) (p := (1:ℝ)) (by norm_num)).mpr e).le

lemma nsmul_preserves {q : ℕ} (hq : 0 < q) :
    MeasurePreserving (fun x : UnitAddCircle => q • x) := by
  simpa only [natCast_zsmul] using Measure.measurePreserving_zsmul
    (volume : Measure UnitAddCircle) (show (q:ℤ) ≠ 0 by omega)

variable {d q m : ℕ}

def Lifts (q : ℕ) (E : Set (Torus d)) : Prop :=
  ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → ∀ ⦃z⦄, z ∈ E → x+z = y+y →
    ∀ i, frac (q • x i) + frac (q • z i) = frac (q • y i) + frac (q • y i)

def torusRates : Set ℝ :=
  {r | ∃ (d q : ℕ) (E : Set (Torus d)), 0 < d ∧ 0 < q ∧ MeasurableSet E ∧
    Lifts q E ∧ r = volume.real E ^ (d⁻¹ : ℝ)}

def cT := sSup torusRates

theorem torusRates_bdd : BddAbove torusRates := by
  refine ⟨1,?_⟩
  rintro _ ⟨d,q,E,_,_,_,_,rfl⟩
  exact Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity)

theorem torusRates_nonempty : torusRates.Nonempty :=
  ⟨_,1,1,∅,one_pos,one_pos,MeasurableSet.empty,fun _ h => False.elim h,rfl⟩

theorem cT_le_one : cT ≤ 1 := by
  apply csSup_le torusRates_nonempty
  rintro _ ⟨d,q,E,_,_,_,_,rfl⟩
  exact Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity)

variable {E : Set (Torus d)}

lemma Lifts.rate (h : Lifts q E) (hd : 0 < d) (hq : 0 < q) (hE : MeasurableSet E) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ cT :=
  le_csSup torusRates_bdd ⟨d,q,E,hd,hq,hE,h,rfl⟩

theorem exists_lifts {r} (h : r < cT) :
    ∃ (d q : ℕ) (E : Set (Torus d)), 0 < d ∧ 0 < q ∧ MeasurableSet E ∧
      Lifts q E ∧ r < volume.real E ^ (d⁻¹ : ℝ) := by
  obtain ⟨_,⟨d,q,E,hd,hq,hE,he,rfl⟩,hr⟩ := exists_lt_of_lt_csSup torusRates_nonempty h
  exact ⟨d,q,E,hd,hq,hE,he,hr⟩

def energy (q : ℕ) (x : Torus d) := ∑ i, frac (q • x i) ^ 2

@[fun_prop] lemma energy_measurable (q d : ℕ) : Measurable (energy (d := d) q) := by
  unfold energy
  fun_prop

lemma energy_nonneg (q : ℕ) (x : Torus d) : 0 ≤ energy q x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma energy_le (q : ℕ) (x : Torus d) : energy q x ≤ d := by
  have a (i) (_ : i ∈ Finset.univ) : frac (q • x i) ^ 2 ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := frac_range (q • x i)
    nlinarith
  exact (sum_le_sum (g := fun _ => (1:ℝ)) a).trans (by simp)

lemma Lifts.energy_defect (h : Lifts q E) {x y z} (hx : x ∈ E) (hy : y ∈ E)
    (hz : z ∈ E) (e : x+z = y+y) (i : Fin d) :
    2 * (frac (q • x i) - frac (q • y i)) ^ 2 ≤ energy q x + energy q z - 2 * energy q y := by
  unfold energy
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  have h₁ (j) : frac (q • x j)^2 + frac (q • z j)^2 - 2 * frac (q • y j)^2 =
      2 * (frac (q • x j) - frac (q • y j)) ^ 2 := by
    rw [show frac (q • z j) = 2 * frac (q • y j) - frac (q • x j) by
      linarith [h hx hy hz e j]]
    ring
  simp_rw [h₁]
  exact single_le_sum (f := fun j => 2 * (frac (q • x j) - frac (q • y j))^2)
    (fun _ _ => by positivity) (mem_univ i)

/-- A strict inequality for any step surviving the indicated multiple. -/
def Potential (q : ℕ) (E : Set (Torus d)) (f : Torus d → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → ∀ ⦃z⦄, z ∈ E → x+z = y+y →
    2*f y ≤ f x + f z ∧ (f x+f z ≤ 2*f y → q • x = q • y)

lemma Lifts.potential (h : Lifts q E) : Potential q E (energy q) := by
  intro x hx y hy z hz e
  constructor
  · unfold energy
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j _
    nlinarith [h hx hy hz e j,sq_nonneg (frac (q • x j) - frac (q • z j)),
      congrArg (fun r : ℝ => r^2) (h hx hy hz e j)]
  · intro hh
    funext i
    have he : frac (q • x i) = frac (q • y i) := by
      nlinarith [h.energy_defect hx hy hz e i]
    simpa using congrArg (fun x : ℝ => (x : UnitAddCircle)) he

lemma grid_cancel [NeZero m] (hc : q.Coprime m) (t : Torus d) {x y : Fin d → ZMod m}
    (e : q • grid t x = q • grid t y) : x = y := by
  funext i
  have he := congrFun e i
  simp only [Pi.smul_apply, grid, smul_add, add_left_inj, ← map_nsmul] at he
  have hf := ZMod.toAddCircle_inj.mp he
  simp only [nsmul_eq_mul] at hf
  exact ((ZMod.isUnit_iff_coprime q m).mpr hc).mul_right_inj.mp hf

lemma Potential.transfer [NeZero m] {f : Torus d → ℝ} (h : Potential q E f)
    (hc : q.Coprime m) (hd : 0 < d) (hE : MeasurableSet E) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m := by
  obtain ⟨t,s,hs,hn⟩ := sample_grid m hE
  obtain ⟨r,hr⟩ := rank_real (fun i : s => -f (grid t i.val))
  let w (i : s) := i.val
  have h₁ : (s.card : ℝ) ≤ capacity (P m) ^ d := by
    rw [← Fintype.card_coe]
    apply list_bound (P_diag m) hd w r
    intro i j k e
    have e' : i.val + k.val = j.val + j.val := funext e
    have hy := h (hs _ i.property) (hs _ j.property) (hs _ k.property) (grid_ap t e')
    by_cases a : -f (grid t i.val) < -f (grid t j.val)
    · exact .inl (hr i j a)
    by_cases b : -f (grid t k.val) < -f (grid t j.val)
    · exact .inr (.inl (hr k j b))
    have hi := grid_cancel hc t (hy.2 (by linarith))
    rw [hi] at e'
    exact .inr (.inr ⟨Subtype.ext hi,Subtype.ext (add_left_cancel e').symm⟩)
  have hp := one_le_capacity (P_diag m)
  have hm : 0 < m := NeZero.pos m
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne', div_pow,
    le_div_iff₀ (by positivity), mul_comm]
  exact hn.trans h₁

theorem Lifts.transfer [NeZero m] (h : Lifts q E) (hc : q.Coprime m) (hd : 0 < d)
    (hE : MeasurableSet E) : volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m :=
  h.potential.transfer hc hd hE

end
end Shannon
