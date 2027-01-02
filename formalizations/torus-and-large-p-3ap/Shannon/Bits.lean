module

public import Shannon.Projection
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# The auxiliary question modulo powers of two

Only the parity of a step is prescribed. The supremum is taken jointly
over the exponent and the dimension.
-/

namespace Shannon
noncomputable section
open MeasureTheory Finset

theorem dyadicRates_nonempty : dyadicRates.Nonempty :=
  ⟨_,1,1,one_pos,one_pos,∅,fun _ h => False.elim <| notMem_empty _ h,rfl⟩

theorem dyadicRates_one : ∀ r ∈ dyadicRates, r ≤ 1 := by
  rintro _ ⟨k,m,hk,hm,S,_,rfl⟩
  have hp := Fintype.card_pos (α := Digits k m)
  apply Real.rpow_le_one (by unfold proportion; positivity) _ (by positivity)
  rw [proportion,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast card_le_univ _

theorem rho_le_one : rho ≤ 1 := csSup_le dyadicRates_nonempty dyadicRates_one

namespace Dyadic
variable {k m n : ℕ}

lemma translate {G X : Type} [Fintype G] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    (S : Finset G) {f : X → G} (hf : Measurable f) {A : Set X} (hA : MeasurableSet A) :
    ∃ t : G, MeasurableSet {x ∈ A | f x - t ∈ S} ∧
      proportion S * volume.real A ≤ volume.real {x ∈ A | f x - t ∈ S} := by
  classical
  let B (t : G) := {x ∈ A | f x - t ∈ S}
  have hB (t) : MeasurableSet (B t) :=
    hA.inter <| (S.finite_toSet.measurableSet.preimage <|
      (measurable_of_countable (fun u : G => u - t)).comp hf)
  let I (t : G) := (B t).indicator (1 : X → ℝ)
  have h (x : X) : ∑ t, I t x = A.indicator (fun _ => (S.card : ℝ)) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      calc
        _ = ∑ t : G, if t ∈ S then (1:ℝ) else 0 :=
          Fintype.sum_equiv (Equiv.subLeft (f x)) _ _ (fun t => by
            simp [I,B,Set.indicator,hx])
        _ = _ := by simp
    · simp [I,B,Set.indicator,hx]
  have e : ∑ _t : G, proportion S * volume.real A ≤ ∑ t, volume.real (B t) := by
    have h' (t) (_ : t ∈ univ) : Integrable (I t) :=
      (integrable_const (1:ℝ)).indicator (hB t)
    have h'' (t) : ∫ x, I t x = volume.real (B t) := by
      exact integral_indicator_one (hB t)
    have ht := integral_finsetSum _ h'
    simp_rw [h,h''] at ht
    rw [← ht,integral_indicator_const _ hA,smul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
    have hp := Fintype.card_pos (α := G)
    unfold proportion
    apply le_of_eq
    field_simp
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty e
  exact ⟨t,hB t,ht⟩

def digit (k P : ℕ) (x : UnitAddCircle) : ZMod (2^k) := (⌊(P:ℝ)*frac x⌋ : ℤ)

@[fun_prop] lemma measurable_digit (k P : ℕ) : Measurable (digit k P) :=
  (measurable_of_countable (fun i : ℤ => (i : ZMod (2^k)))).comp
    ((measurable_const.mul measurable_frac).floor)

lemma digit_sub {P : ℕ} {x y : UnitAddCircle} (h : P • x = P • y) :
    ∃ a : ℤ, (P:ℝ)*(frac x - frac y) = a ∧ digit k P x - digit k P y = (a : ZMod (2^k)) := by
  have e : (((P:ℝ)*(frac x-frac y) : ℝ) : UnitAddCircle) = 0 := by
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul,AddCircle.coe_sub,coe_frac,coe_frac,smul_sub,h,
      sub_self]
  obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_iff _).mp e
  rw [zsmul_eq_mul,mul_one] at ha
  refine ⟨a,ha.symm,?_⟩
  have he : (P:ℝ)*frac x = P*frac y+a := by linarith
  simp [digit,he,Int.floor_add_intCast]

lemma digit_ap {P : ℕ} (hd : 2^k ∣ P) {x y z : UnitAddCircle}
    (h : x+z = y+y) (he : P • x = P • y) :
    digit k P x + digit k P z = digit k P y + digit k P y := by
  have hz : P • z = P • y := by
    have hs := congrArg (P • ·) h
    rw [smul_add,smul_add,he] at hs
    exact add_left_cancel hs
  obtain ⟨a,ha,ha'⟩ := digit_sub (k := k) he
  obtain ⟨b,hb,hb'⟩ := digit_sub (k := k) hz
  have he' : (((frac x + frac z - (frac y + frac y)) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_add,coe_frac,coe_frac,coe_frac,h,sub_self]
  obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff _).mp he'
  rw [zsmul_eq_mul,mul_one] at hl
  have hh : a+b = (P:ℤ)*l := by
    have e : (a:ℝ)+b = (P:ℝ)*l := by nlinarith
    exact_mod_cast e
  have hz' : ((a+b:ℤ) : ZMod (2^k)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (hh ▸ dvd_mul_of_dvd_left (by exact_mod_cast hd) _)
  rw [Int.cast_add,← ha',← hb'] at hz'
  linear_combination (norm := abel) hz'

lemma descend {P : ℕ} (hk : 0 < k) {x y : UnitAddCircle}
    (he : (2*P) • x = (2*P) • y)
    (ht : Even (digit k (2*P) x - digit k (2*P) y)) : P • x = P • y := by
  obtain ⟨a,ha,ha'⟩ := digit_sub (k := k) he
  rw [ha'] at ht
  have h₂ := ht.map (ZMod.castHom (dvd_pow_self (2:ℕ) hk.ne') (ZMod 2))
  rw [map_intCast,even_iff_two_dvd] at h₂
  rw [show (2 : ZMod 2) = 0 by decide,zero_dvd_iff] at h₂
  obtain ⟨b,hb⟩ : Even a := by
    rw [even_iff_two_dvd]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h₂
  have h : (P:ℝ)*(frac x - frac y) = b := by
    push_cast at ha
    rw [hb] at ha
    push_cast at ha
    linarith
  have hi : (((P:ℝ)*(frac x-frac y) : ℝ) : UnitAddCircle) = 0 := by
    rw [h]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨b,by rw [zsmul_eq_mul,mul_one]⟩
  rwa [← nsmul_eq_mul,AddCircle.coe_nsmul,AddCircle.coe_sub,coe_frac,coe_frac,
    smul_sub,sub_eq_zero] at hi

end Dyadic
end
end Shannon
