module

public import Shannon.Readings
public import Shannon.Partition

@[expose] public section

/-!
# A terminal block with a translation depending on earlier coordinates

The shift in the terminal witness is divided by its projection integer.
The division is performed measurably, and independently of any extra
alphabet tensored onto the terminal product.
-/

namespace Shannon.TorusBlock
noncomputable section
open Set MeasureTheory Alphabet

variable {n d e : ℕ}

private theorem skew {t : Torus d → Torus e} (ht : Measurable t) :
    MeasurePreserving (fun x : Torus d × Torus e => (x.1,x.2+t x.1)) := by
  have hm : Measurable (fun x : Torus d × Torus e => (x.1,x.2+t x.1)) := by fun_prop
  refine ⟨hm,?_⟩
  apply Measure.ext
  intro E he
  rw [Measure.map_apply hm he,Measure.volume_eq_prod,Measure.prod_apply (he.preimage hm),
    Measure.prod_apply he]
  exact lintegral_congr fun x =>
    (measurePreserving_add_right volume (t x)).measure_preimage
      (he.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet

private lemma division {M : ℕ} (hM : 0 < M) :
    ∃ u : Torus e → Torus e, Measurable u ∧ ∀ x, M • u x = x := by
  refine ⟨fun x i => ((frac (x i)/M : ℝ) : UnitAddCircle),?_,?_⟩
  · apply Measurable.of_eval
    intro i
    exact (AddCircle.continuous_mk' 1).measurable.comp
      ((measurable_frac.comp (measurable_pi_apply i)).div_const _)
  intro x
  funext i
  simp only [Pi.smul_apply,← AddCircle.coe_nsmul,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0),coe_frac]

private lemma rearrange {M : ℕ} (hM : 0 < M)
    {f : Torus n →+ Torus d × Torus e} (hf : MeasurePreserving f)
    {t : Torus d → Torus e} (ht : Measurable t) (X : Alphabet) :
    MeasurePreserving (fun x : Torus n × X =>
      ((f (M • x.1)).1, (f x.1).2 + t (f (M • x.1)).1, x.2)) := by
  have hm : MeasurePreserving (fun x => ((f (M • x)).1, (f x).2)) := by
    simp only [map_nsmul,Prod.smul_fst]
    exact ((stretch d hM).prod (MeasurePreserving.id _)).comp hf
  exact (measurePreserving_prodAssoc _ _ _).comp
    (((skew ht).comp hm).prod (MeasurePreserving.id _))

variable [p : Policy] {P : Set (Torus d)} {Q : Set (Torus e)} {E : Set (Torus n)}

lemma lower (h : TorusBlock p.split E P Q) (hp : p.unrestricted)
    (he : MeasurableSet E) (ha : MeasurableSet P) (hb : MeasurableSet Q) (X : Alphabet) :
    volume.real P * (region Q hb ⊗ₐ X).value ≤ (region E he ⊗ₐ X).value := by
  rcases (measureReal_nonneg (μ := volume) (s := P)).eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul]
    exact nonneg _
  rw [mul_comm,← le_div_iff₀ h₀]
  apply bound
  rintro k T ⟨hT,hsub,s,hs⟩
  rw [le_div_iff₀ h₀,mul_comm]
  obtain ⟨f,hf,t,ht,keep,L,hL,inj,read⟩ := h
  let M := multiplier k
  let N := multiplier s
  have hm := multiplier_pos k
  have hn := multiplier_pos s
  obtain ⟨v,hv,hv'⟩ := division (e := e) hm
  let a (x : Torus n × X) := M • x.1
  let g : Torus n × X →+ Torus e × X :=
    AddMonoidHom.mk' (fun x => ((f x.1).2,x.2)) (by intros; simp)
  let u (x : Torus n × X) : Torus e × X := (v (t (f (a x)).1),0)
  let F (x : Torus n × X) := ((f (a x)).1,g x+u x)
  have hF : MeasurePreserving F := by
    have eq (x) : F x = ((f (a x)).1,(f x.1).2+v (t (f (a x)).1),x.2) :=
      Prod.ext rfl (Prod.ext rfl (add_zero _))
    rw [show F = _ from funext eq]
    exact rearrange hm hf (hv.comp ht) X
  let K := F ⁻¹' (P ×ˢ T)
  have hmK : MeasurableSet K := (ha.prod hT).preimage hF.measurable
  rw [← measureReal_prod_prod]
  apply (hF.measureReal_preimage (ha.prod hT).nullMeasurableSet).ge.trans
  have members (x) (hx : x ∈ K) : a x ∈ E ∧ M • x.2 ∈ X.support := by
    have hq : M • (g x + u x).1 ∈ Q := (hsub _ hx.2).1
    have hw : M • (x.2+0) ∈ X.support := (hsub _ hx.2).2
    refine ⟨keep _ hx.1 ?_,by rwa [add_zero] at hw⟩
    change M • ((f x.1).2 + v (t (f (a x)).1)) ∈ Q at hq
    rw [smul_add,hv'] at hq
    rwa [show M • (f x.1).2 = (f (a x)).2 by simp [a]] at hq
  refine Accepts.le (A := region E he ⊗ₐ X) (E := K) (k := k) ⟨hmK,members,L*(L*M*N),?_⟩
  let R : Weak (Torus n × X) := fun x y z =>
    inside K x y z ∧ L • (f (a x)).1 = L • (f (a y)).1 ∧ u x = u y ∧ u y = u z
  have hr : Tested (inside K) R := by
    have h := read.tested.hom (g := a) ((stretch n hm).measurable.comp measurable_fst)
      (fun x y => smul_add _ x.1 y.1)
    apply ((Tested.done fun _ _ _ => id).both (h.weaken ?_)).mono
    · rintro x y z ⟨b,c,d,e⟩
      exact ⟨b,c,by unfold u;rw [d],by unfold u;rw [e]⟩
    rintro x y z ⟨hx,hy,hz,eq⟩
    refine ⟨(members _ hx).1,(members _ hy).1,(members _ hz).1,?_⟩
    unfold a
    rw [← smul_add,← smul_add,show x.1+z.1=y.1+y.1 from congrArg Prod.fst eq]
  have hg : Measurable g := (hf.measurable.snd.comp measurable_fst).prodMk measurable_snd
  have hlu : Measurable (fun x => g x + u x) := hF.measurable.snd
  have h' : Tested R (fun x y _ => N • g x = N • g y) := by
    apply ((Tested.done fun _ _ _ => id).both ((hs.shift g hg hlu).weaken ?_)).mono
    · rintro x y z ⟨r,b⟩
      rwa [smul_add,smul_add,r.2.2.1,add_left_inj] at b
    rintro x y z ⟨⟨hx,hy,hz,h⟩,_,a,b⟩
    refine ⟨⟨a,b⟩,hx.2,hy.2,hz.2,?_⟩
    rw [a,← b,add_add_add_comm,← map_add,h,map_add,add_add_add_comm]
  apply (hr.both (hr.trans h')).mono
  rintro x y z ⟨⟨_,hxy,_⟩,h'⟩
  apply smul_of_dvd (cofinal hp (Nat.mul_pos hL (Nat.mul_pos (Nat.mul_pos hL hm) hn)))
  apply Prod.ext
  · change (L*(L*M*N)) • x.1 = (L*(L*M*N)) • y.1
    rw [mul_smul L,mul_smul L]
    apply inj
    rw [map_nsmul,map_nsmul]
    apply Prod.ext
    · simp only [a,map_nsmul,Prod.smul_fst,← mul_smul] at hxy
      exact smul_of_dvd (dvd_mul_right _ _) hxy
    exact smul_of_dvd (dvd_mul_left _ _) (congrArg Prod.fst h')
  exact smul_of_dvd ((dvd_mul_left _ _).trans (dvd_mul_left _ _)) (congrArg Prod.snd h')

end
end Shannon.TorusBlock
