module

public import Shannon.Spare.Endpoint

@[expose] public section

/-!
# One more coordinate of a paired endpoint test
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral

lemma band_integral {l u : ℝ} (hl : l ≤ u) (hu : u ≤ l+2) (f : UnitAddCircle → ℝ) :
    ∫ x in band l u, f x = (∫ t in l..u, f (angle t)) / 2 := by
  rw [← MeasureTheory.integral_indicator (band_open l u).measurableSet,
    integrate_angle _ (fun t => f (angle t)) hu,integral_of_le hl,
    setIntegral_congr_set Ioo_ae_eq_Ioc]
  intro t ht
  have hh : angle t ∈ band l u ↔ t < u := by
    refine ⟨?_, fun e => ⟨t,⟨ht.1,e⟩,rfl⟩⟩
    rintro ⟨v,⟨hv,hv'⟩,he⟩
    obtain rfl := angle_inj (by linarith [ht.1]) (by linarith [ht.2]) he
    exact hv'
  simp [indicator,hh]

namespace Probe
namespace Tag

variable {A : Alphabet} (T : Tag A) (S : Step ℝ) (e : ℝ)

def step : Tag (A ⊗ₐ interval e) where
  U := T.U ×ˢ band 0 1
  hm := T.hm.prod (band_open _ _).measurableSet
  budget x := (S.d+S.b*T.budget x.1-rep 0 x.2)/S.a
  hb := (((T.hb.comp measurable_fst).const_mul _).const_add _ |>.sub
    ((rep_meas _).comp measurable_snd)).div_const _
  free x := T.free x.1
  hf := T.hf.preimage measurable_fst
  p := T.p
  reads := by
    have h := T.reads.map (measurable_fst (β := UnitAddCircle))
    have a : Staged (inside (band 0 1)) (fun x y z =>
        x = y ∧ rep 0 x = rep 0 y ∧ rep 0 y = rep 0 z) := by
      apply (Staged.measure (rep 0) (rep_meas _) ?_).mono
      · rintro _ _ _ ⟨⟨⟨x,⟨hx,hx'⟩,rfl⟩,⟨y,⟨hy,hy'⟩,rfl⟩,_⟩,e⟩
        refine ⟨?_,e⟩
        rw [rep_angle ⟨hx,by linarith⟩,rep_angle ⟨hy,by linarith⟩] at e
        exact congrArg angle e.1
      rintro _ _ _ ⟨⟨x,⟨hx,hx'⟩,rfl⟩,⟨y,⟨hy,hy'⟩,rfl⟩,⟨z,⟨hz,hz'⟩,rfl⟩,h⟩
      rw [← map_add,← map_add] at h
      have he := angle_inj (by linarith) (by linarith) h
      rw [rep_angle ⟨hx,by linarith⟩,rep_angle ⟨hy,by linarith⟩,rep_angle ⟨hz,by linarith⟩]
      linarith
    apply ((h.weaken fun _ _ _ t => ⟨t.1.1,t.2.1.1,t.2.2.1.1,congrArg Prod.fst t.2.2.2⟩).both
      ((a.map measurable_snd).weaken fun _ _ _ t =>
        ⟨t.1.2,t.2.1.2,t.2.2.1.2,congrArg Prod.snd t.2.2.2⟩)).mono
    rintro x y z ⟨⟨he,ha,hb⟩,hf,ha',hb'⟩
    exact ⟨Prod.ext he (congrArg ((2^T.p : ℕ) • ·) hf),by rw [ha,ha'],by rw [hb,hb']⟩

variable {S e}

lemma cost_step (hg : S.Good) (e) {L} (hL : ∀ S ∈ L, S.Good) (w)
    (h : ∀ x ∈ T.U, T.budget x ∈ Ioo (0:ℝ) 2) :
    T.integral (endpoint e (S::L) w) =
      2 * (T.step S e).integral (endpoint e L (fun n => w (n+1))) := by
  let F := endpoint e L (fun n => w (n+1))
  let f (x : A × UnitAddCircle) :=
    F (T.free x.1) 0 ((S.d+S.b*T.budget x.1-rep 0 x.2)/S.a)
  have hi : Integrable f := (T.step S e).integrable e (fun n => w (n+1)) hL
  change _ = 2 * ∫ x in T.U ×ˢ band 0 1, f x ∂(volume.prod volume)
  rw [setIntegral_prod f hi.integrableOn,← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun T.hm
  intro x hx
  dsimp only
  rw [endpoint_cons,ite_eq_left (h x hx),Step.window hg (endpoint_valid e _ hL (T.free x)),
    band_integral zero_le_one (by norm_num),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  dsimp only [f]
  rw [rep_angle ⟨ht.1,by linarith [ht.2]⟩]
  rfl

variable [regime : Policy] {V : Prices} {P : Probe V}

lemma advance (hg : S.Good) (he : 0 < e) (hs : e ≤ 0.4)
    (h : ∀ x ∈ T.U, T.budget x ∈ Ioo (0:ℝ) 2) :
    (T.step S e).bill P ≤ T.bill (S.use hg P he hs) := by
  apply V.pay_map (A := (A ⊗ₐ interval e) ⊗ₐ P.base) (B := A ⊗ₐ interval e ⊗ₐ P.base)
    ((measurePreserving_prodAssoc _ _ _).symm _) MeasurableEquiv.prodAssoc.symm.injective
    (fun _ _ => rfl) ((T.step S e).measurable P) (T.measurable _)
  rintro ⟨x,y,z⟩ ⟨⟨hx,⟨t,ht,rfl⟩⟩,hz,hf⟩
  have hx' := h x hx
  have ha : angle t ∈ (interval e).support := by
    rw [interval_support]
    exact ⟨t,⟨by linarith [ht.1],ht.2⟩,rfl⟩
  refine ⟨hx,⟨ha,hz⟩,hf.imp_right fun p => ?_⟩
  refine Or.inl ⟨show stay false (0+5*T.budget x) from ?_,t,ht,rfl,?_⟩
  · norm_num [stay,Tests.count]
    constructor <;> linarith [hx'.1,hx'.2]
  change ((S.d+S.b*T.budget x-rep 0 (angle t))/S.a,z) ∈ P.sets false at p
  rw [rep_angle ⟨ht.1,by linarith [ht.2]⟩] at p
  change (0+1/S.a*remain straight false (S.d+S.b*(0+1/5*(0+5*T.budget x))) t,z) ∈ P.sets false
  simp [remain,Tests.v,straight]
  convert p using 1
  congr 1
  ring

end Tag
end Probe
end
end Shannon
