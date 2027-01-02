module

public import Corners.Riesz.Rearrange

/-!
# Balancing the three radii

To shrink one radius and enlarge the other at fixed product, keep the
common part and exchange the two coordinates with reciprocal scalings
on the excess. Two such operations make all three radii equal.
-/

@[expose] public section
noncomputable section
namespace Corners.Riesz
open Set MeasureTheory Ball
open scoped ENNReal

variable {d : ℕ} {r s t p q k : ℝ}

def J (d : ℕ) (r s t : ℝ) := volume.real (sumsIn (disk d r) (disk d s) (disk d t))

lemma jt : Region (sumsIn (disk d r) (disk d s) (disk d t)) := ball.tri ball disk_meas

lemma swap (d : ℕ) (r s t : ℝ) : J d r s t = J d s r t := by
  have f : MeasurePreserving (@Prod.swap (Vec d) (Vec d)) := Measure.measurePreserving_swap
  refine Eq.trans ?_ (f.measureReal_preimage (s := sumsIn (disk d s) (disk d r) (disk d t))
    jt.meas.nullMeasurableSet)
  unfold J
  congr 1
  ext x
  simp [sumsIn,add_comm,and_left_comm]

lemma cycle (d : ℕ) (r s t : ℝ) : J d r s t = J d t r s := by
  have f : MeasurePreserving (fun z : Vec d × Vec d => (z.1+z.2,-z.1)) :=
    measurePreserving_add_prod_neg_right volume volume
  refine Eq.trans ?_ (f.measureReal_preimage (s := sumsIn (disk d t) (disk d r) (disk d s))
    jt.meas.nullMeasurableSet)
  unfold J
  congr 1
  ext x
  simp [sumsIn,disk,and_assoc,and_comm]

lemma rad_scale (hk : 0 ≤ k) (x : Vec d) : rad (k • x) = k * rad x := by
  rw [rad,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk,rad]

lemma exchange (d : ℕ) (hk : 0 < k) :
    MeasurePreserving (fun z : Vec d × Vec d => (k • z.2,k⁻¹ • z.1)) := by
  let μ := (volume : Measure (Vec d))
  have h {u : ℝ} (hpos : 0 < u) : MeasurePreserving (fun x : Vec d => u • x)
      μ (ENNReal.ofReal (u^d)⁻¹ • μ) := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_addHaar_smul μ hpos.ne',Module.finrank_pi,Fintype.card_fin,abs_of_pos
      (by positivity)]
  have f := (h hk).prod (h (inv_pos.mpr hk))
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul (by positivity),inv_pow,inv_inv,inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one,one_smul] at f
  exact f.comp Measure.measurePreserving_swap

lemma shorter {x y : Vec d} (hk : 1 ≤ k) (h : k * rad y ≤ rad x) :
    rad (k • y + k⁻¹ • x) ≤ rad (x+y) := by
  have hp : 0 < k := by linarith
  have e : rad (x+y)^2 - rad (k • y + k⁻¹ • x)^2 =
      (1-(k⁻¹)^2) * (rad x^2 - (k*rad y)^2) := by
    simp only [rad_sq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_pow,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  have u : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have v := mul_nonneg (show 0 ≤ 1-(k⁻¹)^2 by nlinarith [inv_pos.mpr hp])
    (sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg hp.le (rad_nn y)) h 2))
  nlinarith [rad_nn (x+y)]

lemma move_le {X : Type} [MeasureSpace X] {A B : Set X} (ha : Region A) (hb : Region B)
    {f : X → X} (hf : MeasurePreserving f) (h : A \ B ⊆ f ⁻¹' (B \ A)) :
    volume.real A ≤ volume.real B := by
  have h1 := (measureReal_mono h ((hb.diff ha.meas).pre hf).fin).trans_eq
    (hf.measureReal_preimage (hb.meas.diff ha.meas).nullMeasurableSet)
  have h2 := measureReal_inter_add_sdiff (s := B) ha.meas hb.fin
  rw [inter_comm] at h2
  linarith [measureReal_inter_add_sdiff (s := A) hb.meas ha.fin]

lemma balance (d : ℕ) (t : ℝ) (hs : 0 < s) (h : s ≤ p) (h' : p ≤ r) (e : r*s = p*q) :
    J d r s t ≤ J d p q t := by
  have hp := hs.trans_le h
  let k := p/s
  have hk : 1 ≤ k := (one_le_div hs).mpr h
  have a : 0 < k := by linarith
  have ek : k*s = p := div_mul_cancel₀ p hs.ne'
  have eq : k*q = r := by unfold k; field_simp; linarith
  have hq : s ≤ q := (mul_le_mul_iff_right₀ a).mp (by rw [ek,eq]; exact h')
  apply move_le jt jt (exchange d a)
  rintro ⟨x,y⟩ ⟨⟨hx,hy,hz⟩,hn⟩
  change rad x ≤ r at hx
  change rad y ≤ s at hy
  change rad (x+y) ≤ t at hz
  have hxp : p < rad x := lt_of_not_ge fun h => hn ⟨h,hy.trans hq,hz⟩
  have hu : k * rad y ≤ p := (mul_le_mul_of_nonneg_left hy a.le).trans_eq ek
  change (k • y,k⁻¹ • x) ∈ sumsIn (disk d p) (disk d q) (disk d t) \ sumsIn (disk d r) (disk d s) (disk d t)
  simp only [sumsIn,disk,mem_sdiff,mem_ofPred_eq,rad_scale a.le,rad_scale (inv_pos.mpr a).le]
  exact ⟨⟨hu,(inv_mul_le_iff₀ a).mpr (hx.trans_eq eq.symm),
    (shorter hk (hu.trans hxp.le)).trans hz⟩,fun h => hxp.not_ge
      (((inv_mul_le_iff₀ a).mp h.2.1).trans_eq ek)⟩

lemma equal_pair (d : ℕ) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p) (e : r*s = p^2) :
    J d r s p ≤ J d p p p := by
  wlog h : s ≤ r generalizing r s
  · rw [swap]
    exact this hs hr (by linarith) (le_of_not_ge h)
  have l : s ≤ p := by nlinarith
  have u : p ≤ r := by nlinarith
  exact balance d p hs l u (by linarith)

lemma between (d : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hp : 0 < p)
    (l : s ≤ p) (u : p ≤ r) (e : r*s*t = p^3) :
    J d r s t ≤ J d p p p := by
  have h : r*s = p*(r*s/p) := by field_simp
  apply (balance d t hs l u h).trans
  rw [← cycle]
  exact equal_pair d (by positivity) ht hp (by field_simp; linarith)

theorem balanced (d : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hp : 0 < p)
    (e : r*s*t = p^3) : J d r s t ≤ J d p p p := by
  wlog h : s ≤ r generalizing r s
  · rw [swap]
    exact this hs hr (by linarith) (le_of_not_ge h)
  rcases le_or_gt s p with l|l
  · rcases le_or_gt p r with u|u
    · exact between d hr hs ht hp l u e
    · have v : p ≤ t := by
        by_contra! k
        have := mul_lt_mul_of_pos_left k (mul_pos hr hs)
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul u.le (h.trans u.le) hs.le hp.le) hp.le]
      rw [cycle]
      exact between d ht hr hs hp u.le v (by linarith)
  · have v : t ≤ p := by
      by_contra! k
      have := mul_lt_mul_of_pos_left k (mul_pos hr hs)
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (l.le.trans h) l.le hp.le hr.le) hp.le]
    rw [cycle,swap]
    exact between d hr ht hs hp v (l.le.trans h) (by linarith)

lemma disk_unit (d : ℕ) : unitDisk d = disk d 1 := by
  ext x
  change (∑ i, (x i)^2) ≤ 1 ↔ rad x ≤ 1
  rw [← rad_sq]
  constructor <;> intro h <;> nlinarith [rad_nn x]

lemma ratio_eq (d : ℕ) : ballRatio d = J d 1 1 1 / vol d 1 ^ 2 := by
  simp only [ballRatio,disk_unit,J,vol]

lemma ratio_nn (d : ℕ) : 0 ≤ ballRatio d := div_nonneg measureReal_nonneg (sq_nonneg _)

lemma J_scale (d : ℕ) (hp : 0 < p) : J d p p p = (p^d)^2 * J d 1 1 1 := by
  have e : sumsIn (disk d p) (disk d p) (disk d p) =
      (fun x : Vec d × Vec d => p⁻¹ • x) ⁻¹' sumsIn (disk d 1) (disk d 1) (disk d 1) := by
    ext x
    simp [sumsIn,disk,← smul_add,rad_scale (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
  have : (volume : Measure (Vec d × Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) (volume : Measure (Vec d))
  rw [J,e,measureReal_def,Measure.addHaar_preimage_smul volume (inv_ne_zero hp.ne'),
    Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,inv_pow,inv_inv,
    pow_add,← sq,abs_of_nonneg (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

end Corners.Riesz
