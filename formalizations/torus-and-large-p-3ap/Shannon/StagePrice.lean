module

public import Shannon.ProjectedArcs

@[expose] public section

/-!
# Ordered measurements and projected capacity

The ordered measurements are useful for composing blocks. Taking powers
and cutting into layers converts them to the single potential required
in the definition of projected capacity. This also works with checks on
dyadic torsion under the hypothesis on the dyadic supremum.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet

namespace projected

lemma pull {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [MeasureSpace G] [MeasureSpace H] [IsProbabilityMeasure (volume : Measure G)]
    [SigmaFinite (volume : Measure H)]
    {A : Set G} {B : Set H} (f : G ≃ᵐ H) (hm : MeasurePreserving f)
    (ha : ∀ x y, f (x+y) = f x+f y) (hs : ∀ x, f x ∈ B → x ∈ A) :
    projected B ≤ projected A := by
  apply upper
  rintro r ⟨hr,n,hn,h⟩
  apply lower hn hr
  apply h.pull (MeasurableEquiv.piCongrRight fun _ : Fin n => f)
  · exact volume_preserving_pi (fun _ => hm)
  · exact fun x y => funext fun i => ha (x i) (y i)
  exact fun _ hx => mem_boxPower.mpr fun i => hs _ (mem_boxPower.mp hx i)

variable {d M L : ℕ} {E A : Set (Torus d)}

private lemma flat_add (n d) (x y) : flatten UnitAddCircle n d (x+y) =
    flatten UnitAddCircle n d x + flatten UnitAddCircle n d y := by
  let f := flatten UnitAddCircle n d
  apply f.symm.injective
  change f.symm (f _) = f.symm (f x) + f.symm (f y)
  rw [f.symm_apply_apply,f.symm_apply_apply,f.symm_apply_apply]

private lemma flat_mem {n : ℕ} (x) (hx : flatten UnitAddCircle n d x ∈ tensor n A) :
    x ∈ boxPower n A :=
  mem_boxPower.mpr fun i => by
    simpa only [show groupT n d (flatten UnitAddCircle n d x) = x from
      (flatten UnitAddCircle n d).symm_apply_apply x] using mem_tensor.mp hx i

lemma staged (hm : 0 < M) (hl : 0 < L) (he : MeasurableSet E)
    (hk : ∀ x ∈ E, M • x ∈ A) (h : Separates L E) :
    volume.real E ≤ projected A := by
  by_contra! hv
  obtain ⟨r,hr,hr'⟩ := exists_between hv
  have hr₀ := (nonneg A).trans_lt hr
  obtain ⟨n,hn,K,hK,hu,⟨f,hf,hp⟩,hvol⟩ := h.restrict_power he hl hr₀ hr'
  have hp' : Projects (tensor n A) (r^n) := by
    refine ⟨M,L,hm,hl,K,hK,?_,⟨f,hf,?_⟩,hvol.le⟩
    · intro x hx
      apply mem_tensor.mpr
      rw [map_nsmul]
      exact fun i => hk _ (hu x hx i)
    intro x hx y hy z hz e
    obtain ⟨h₁,h₂⟩ := hp hx hy hz e
    exact ⟨h₁,fun eq => h₂ eq.ge⟩
  apply hr.not_ge
  apply lower hn hr₀.le
  exact hp'.pull _ (flatten_mp n d) (flat_add n d) flat_mem

variable [p : Policy]

lemma captured (hm : 0 < M) (hl : 0 < L) (he : MeasurableSet E)
    (hk : ∀ x ∈ E, M • x ∈ A) (h : Captures L E) (ok : p.split → rho = 1) :
    volume.real E ≤ projected A := by
  by_cases hp : p.split
  · obtain ⟨B,guard⟩ := Tested.guard h
    suffices ∀ r ∈ closure dyadicRates, r^B * volume.real E ≤ projected A by
      simpa [ok hp] using this rho (csSup_mem_closure dyadicRates_nonempty ⟨1,dyadicRates_one⟩)
    apply closure_minimal _ (isClosed_le ((continuous_pow B).mul continuous_const) continuous_const)
    rintro _ ⟨k,m,hk',hm',U,hu,rfl⟩
    let P := 2^k
    have hP : 0 < P := by unfold P; positivity
    have ha := (tensor_measurable m he).preimage (stretch (m*d) hP).measurable
    obtain ⟨K,hK,hK',hv,hr⟩ := guard k m hk' U hu _ ha
    rw [(stretch _ hP).measureReal_preimage (tensor_measurable m he).nullMeasurableSet,
      tensor_volume _ he] at hv
    have mem (x) (hx : x ∈ K) (j) : P • groupT m d x j ∈ E := by
      have e : groupT m d (P • x) j ∈ E := mem_tensor.mp (hK hx) j
      rwa [map_nsmul] at e
    have sep : Separates (L*P) K := by
      apply (hr.weaken (T := inside K) ?_).mono
      · intro x y z e
        rw [mul_smul,mul_smul]
        funext i
        obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
        exact congrFun (e j) l
      rintro x y z a
      refine ⟨a,fun j => ⟨mem _ a.1 j,mem _ a.2.1 j,mem _ a.2.2.1 j,?_⟩⟩
      rw [← smul_add,← smul_add]
      exact congrArg (P • ·) (congrFun (congrArg (groupT m d) a.2.2.2) j)
    have hmem (x) (hx : x ∈ K) : (M*P) • x ∈ tensor m A := by
      apply mem_tensor.mpr
      rw [map_nsmul,mul_smul]
      exact fun j => hk _ (mem x hx j)
    have h₁ := staged (Nat.mul_pos hm hP) (Nat.mul_pos hl hP) hK' hmem sep
    have h₂ : projected (tensor m A) ≤ projected A ^ m := by
      rw [← power A]
      exact pull _ (flatten_mp m d) (flat_add m d) flat_mem
    apply le_of_pow_le_pow_left₀ hm'.ne' (nonneg _)
    change (_ ^ B * volume.real E)^m ≤ _
    rw [mul_pow,← pow_mul,mul_comm B m,pow_mul,Real.rpow_inv_natCast_pow
      (by unfold proportion; positivity) hm'.ne']
    exact hv.trans (h₁.trans h₂)
  exact staged hm hl he hk (Tested.plain h hp)

end projected
end
end Shannon
