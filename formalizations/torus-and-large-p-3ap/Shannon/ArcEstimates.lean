module

public import Shannon.ProjectedArcs
public import Shannon.Spare.Estimate

@[expose] public section

/-! # Prices for a single arc and for separated pairs -/

namespace Shannon
noncomputable section
open Alphabet MeasureTheory Set Probe

namespace projected

local instance : Policy := joint

lemma circle_cut {E : Set UnitAddCircle} (he : MeasurableSet E) :
    Alphabet.full.cut E = circle E he := by
  simp [cut,Alphabet.full,circle,he]

lemma interval_target (e : ℝ) :
    ∃ V : Prices, V.val (interval e) = dyadicProjected (angular (-e) 1) := by
  change ∃ V : Prices, V.val (interval e) = dyadicProjected (band (-e) 1)
  rw [dyadic_cost (band_open _ _).measurableSet,← circle_cut]
  exact Prices.exists_at _

lemma limits (e : ℝ) (he : 0 ≤ e) (hs : e ≤ 1/2) :
    1 ≤ 2*dyadicProjected (angular (-e) 1) ∧ 2*projected (angular (-e) 1) ≤ 1+e := by
  obtain ⟨V,hV⟩ := interval_target e
  have hm := le_measure (G := UnitAddCircle) (fun _ => nsmul_preserves)
    (band_open (-e) 1).measurableSet
  rw [band_volume (by linarith),max_eq_right (by linarith)] at hm
  change projected (angular (-e) 1) ≤ _ at hm
  constructor <;> linarith [V.interval_lower he]

lemma at_cube :
    let u := 2*projected (angular (-0.18) 1)
    1.02466 < u ∧ 0.9508560913*u + 1.2718140366 ≤ (2+(u-1)/0.18)*u^2 := by
  obtain ⟨V,hV⟩ := interval_target 0.18
  let a := 2*V.val (interval 0.18)
  let b := 2*projected (angular (-0.18) 1)
  have h : 1.02466 < a := Pooled.cube_gain V
  have h' : a ≤ b := by
    unfold a b
    rw [hV]
    exact mul_le_mul_of_nonneg_left (dyadic_le_projected _) (by norm_num)
  have hp : 0 ≤ 2*(b+a)+(b^2+b*a+a^2-b-a)/0.18-0.9508560913 := by
    rw [show (0.18:ℝ) = 18/100 by norm_num,div_div_eq_mul_div]
    nlinarith [mul_nonneg (by linarith : 0 ≤ b) (by linarith : 0 ≤ a)]
  have hc : 0.9508560913*a + 1.2718140366 ≤ (2+(a-1)/0.18)*a^2 := Pooled.cube_bound V
  refine ⟨h.trans_le h',?_⟩
  change 0.9508560913*b + 1.2718140366 ≤ (2+(b-1)/0.18)*b^2
  rw [show (0.18:ℝ) = 18/100 by norm_num,div_div_eq_mul_div] at hc hp ⊢
  linarith only [hc,mul_nonneg (sub_nonneg.mpr h') hp]

theorem intervals :
    (∀ e : ℝ, 0 ≤ e → e ≤ 1/2 →
      1 ≤ 2*dyadicProjected (angular (-e) 1) ∧ 2*projected (angular (-e) 1) ≤ 1+e) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 1/4 →
      1 + pooledGain e ≤ 2*projected (angular (-e) 1)) ∧
    (let u := 2*projected (angular (-0.18) 1)
     1.02466 < u ∧ 0.9508560913*u + 1.2718140366 ≤ (2+(u-1)/0.18)*u^2) := by
  refine ⟨limits,?_,at_cube⟩
  intro e he hs
  have hl := dyadic_le_projected (angular (-e) 1)
  rcases he.eq_or_lt with rfl | he
  · norm_num [pooledGain]
    rw [← neg_zero]
    linarith [(limits 0 le_rfl (by norm_num)).1]
  have h := ArcWitness.lt (IntervalWitness.pooled he hs) (by unfold pooledGain; positivity)
  linarith

lemma shift [regime : Policy] (V : Prices) (f : ℝ) :
    V.pay Alphabet.full (band 0 (1+f)) = V.val (interval f) := by
  refine le_antisymm ?_ (V.band_value le_rfl)
  apply (V.translate_arc (band_open _ _) (angle f)).trans
  apply V.pay_mono ((band_open _ _).preimage (by fun_prop)).measurableSet
    (band_open _ _).measurableSet
  rintro x ⟨r,hr,he⟩
  exact ⟨r-f,⟨by linarith [hr.1],by linarith [hr.2]⟩,by rw [map_sub,he,add_sub_cancel_right]⟩

lemma extended [p : Policy] (V : Prices) (ok : p.split) (D : Extension) :
    1+D.e*coeff V ≤ 2*V.pay Alphabet.full (separatedArcs D.l D.e) := by
  refine apply_coeff V D.he ?_ fun T => D.quotient T 1 0 ok
  have ht : (terminal V).earn false 1 = 1 :=
    terminal_earn V (i := false) (x := 1) (by norm_num)
  have h := D.quotient (terminal V) 0 1 ok
  norm_num [Probe.J,ht,intervalIntegral.integral_const] at h
  exact le_trans (by nlinarith [D.he,((terminal V).bounds true 1).1]) h

theorem common (A : Set UnitAddCircle) (ha : MeasurableSet A)
    (C : Set UnitAddCircle → ℝ) (p : Policy)
    (h : ∀ E (he : MeasurableSet E), C E = @cost p (circle E he)) :
    ∃ W : Set UnitAddCircle → ℝ,
      W A = C A ∧
      (∀ E, MeasurableSet E → C E ≤ W E ∧ W E ≤ volume.real E) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → E ⊆ F → W E ≤ W F) ∧
      (let g := fun f : ℝ => 2*W (angular (-f) 1)-1
       let η := sSup (insert (0:ℝ)
         ((fun f => (f-f^2/(4-6*f)-3*g f)/(1+g f)) '' Set.Ioc (0:ℝ) 0.193))
       ∃ c : ℝ, 0 ≤ c ∧ 0 ≤ η ∧ Monotone g ∧
        (∀ e : ℝ, 0 < e → e ≤ 1/2 → e*c ≤ g e) ∧
        (p.split → ∀ l e : ℝ, 0 ≤ l → 0 < e → 2*e ≤ 1-l/2 →
          1+e*c ≤ 2*W (separatedArcs l e)) ∧
        0.00274 ≤ (∫ t in (0:ℝ)..0.194, g t) ∧
        0.0038684 ≤ (∫ t in (0:ℝ)..0.194, g t) + 0.094^2*c ∧
        0.0038684 < (∫ t in (0:ℝ)..0.193, g t) + 0.089^2*c ∧
        (∀ l e : ℝ, 0 < e → 2*e ≤ l → 2*e ≤ 1-l/2 →
          let w := 2*W (separatedArcs l e)
          1+e*η ≤ w ∧ ∀ f : ℝ, 0 < f → f ≤ 0.4 →
            1+e*((f-f^2/(4-6*f)-3*g f)/(1+g f)) ≤ w) ∧
        0.0033615 < (∫ t in (0:ℝ)..0.193, g t) + 0.089^2 * η) := by
  let _ : Policy := p
  obtain ⟨V,hV⟩ := Prices.exists_at (circle A ha)
  refine ⟨V.pay Alphabet.full,?_,?_,fun _ _ he hf => V.pay_mono (A := Alphabet.full) he hf,?_⟩
  · rw [Prices.pay,circle_cut ha,hV,h A ha]
  · intro E he
    rw [Prices.pay,circle_cut he,h E he]
    exact ⟨V.cost_bound _,(V.bounds _).2⟩
  have hb (f : ℝ) : 2*V.pay Alphabet.full (angular (-f) 1)-1 = bonus V f := by
    rw [bonus,shift]
    rfl
  simp only [hb]
  refine ⟨coeff V,coeff_nonneg V,Spare.positive V,bonus_mono V,?_,?_,Probe.ordinary V,
    combined V,joint_credit V,?_,Spare.estimate V⟩
  · intro e he hs
    exact bonus_lower V he hs
  · intro ok l e hl he hs
    exact extended V ok ⟨l,e,hl,he,hs⟩
  intro l e he hl hs
  let D : Extension := ⟨l,e,by linarith,he,hs⟩
  have hw : 1 ≤ 2*V.pay Alphabet.full (separatedArcs l e) := by
    have h₀ := Mask.Stripe.nonneg V (D := D) hl
    rw [Mask.Stripe.rate,le_div_iff₀ D.he,zero_mul,sub_nonneg] at h₀
    exact h₀
  have ht (f) (hf : f ∈ Ioc (0:ℝ) 0.4) :
      1+e*((Mask.gain f-3*bonus V f)/(1+bonus V f)) ≤
        2*V.pay Alphabet.full (separatedArcs l e) := by
    rw [bonus,shift,add_sub_cancel]
    exact Mask.price V (D := D) hl hf
  exact ⟨Spare.controls V he hw ht, fun f hf hu => ht f ⟨hf,hu⟩⟩

end projected
end
end Shannon
