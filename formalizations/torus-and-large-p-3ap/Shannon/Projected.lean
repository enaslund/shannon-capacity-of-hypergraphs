module

public import Shannon.Alphabet
public import Shannon.Definitions

@[expose] public section

/-! # Projected capacity for products of arcs -/

noncomputable section
namespace Shannon
open MeasureTheory Set

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [MeasureSpace G] [MeasureSpace H]
  {A : Set G} {B : Set H} {v w : ℝ} {n m : ℕ}

def Uniform (G : Type) [AddCommGroup G] [MeasureSpace G] :=
  ∀ q : ℕ, 0 < q → MeasurePreserving (fun x : G => q • x)

omit [AddCommGroup G] [MeasureSpace G] in
lemma mem_boxPower {x : Fin n → G} : x ∈ boxPower n A ↔ ∀ i, x i ∈ A := by
  simp [boxPower,Set.mem_pi]

omit [AddCommGroup G] in
lemma boxPower_meas (ha : MeasurableSet A) (k : ℕ) : MeasurableSet (boxPower k A) :=
  MeasurableSet.univ_pi fun _ => ha

lemma Uniform.pi [SigmaFinite (volume : Measure G)] (hg : Uniform G) (n : ℕ) :
    Uniform (Fin n → G) := fun q hq =>
  volume_preserving_pi (α' := fun _ : Fin n => G) (β' := fun _ => G)
    (f := fun _ x => q • x) (fun _ => hg q hq)

namespace Projects

lemma zero (A : Set G) : Projects A 0 := by
  refine ⟨1,1,one_pos,one_pos,∅,MeasurableSet.empty,by simp,
    ⟨fun _ => 0,measurable_const,?_⟩,by simp⟩
  simp

lemma pull (h : Projects B v) (f : G ≃ᵐ H) (hm : MeasurePreserving f)
    (ha : ∀ x y, f (x+y) = f x+f y) (hs : ∀ x, f x ∈ B → x ∈ A) :
    Projects A v := by
  obtain ⟨M,L,hM,hL,K,hK,hk,⟨g,hg,hp⟩,hv⟩ := h
  have hf (k : ℕ) (x) : f (k • x) = k • f x := by
    induction k with
    | zero =>
      have h := ha 0 0
      simp only [zero_add] at h
      simpa using (show f 0 = 0 by exact (add_left_cancel (h.symm.trans (add_zero _).symm)))
    | succ k ih => rw [succ_nsmul,ha,ih,succ_nsmul]
  refine ⟨M,L,hM,hL,_,hK.preimage hm.measurable,fun x hx => hs _ (by rw [hf]; exact hk _ hx),
    ⟨g ∘ f,hg.comp hm.measurable,?_⟩,?_⟩
  · intro x hx y hy z hz e
    obtain ⟨h₁,h₂⟩ := hp _ hx _ hy _ hz (by rw [← ha,e,ha])
    exact ⟨h₁,fun he => f.injective (by rw [hf,hf,h₂ he])⟩
  rwa [hm.measureReal_preimage hK.nullMeasurableSet]

lemma upper [IsFiniteMeasure (volume : Measure G)] (h : Projects A v)
    (hg : Uniform G) (ha : MeasurableSet A) : v ≤ volume.real A := by
  obtain ⟨M,_,hM,_,_,_,hk,_,hv⟩ := h
  rw [← (hg M hM).measureReal_preimage ha.nullMeasurableSet]
  exact hv.trans (measureReal_mono hk)

lemma power [SigmaFinite (volume : Measure G)] (h : Projects A v) (hv : 0 ≤ v) (n : ℕ) :
    Projects (boxPower n A) (v^n) := by
  obtain ⟨M,L,hM,hL,K,hK,hk,⟨g,hg,hp⟩,hw⟩ := h
  refine ⟨M,L,hM,hL,_,boxPower_meas hK n,
    fun x hx => mem_boxPower.mpr (fun i => hk _ (mem_boxPower.mp hx i)),
    ⟨fun x => ∑ i, g (x i),by fun_prop,?_⟩,?_⟩
  · intro x hx y hy z hz e
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    have h (i) := hp _ (mem_boxPower.mp hx i) _ (mem_boxPower.mp hy i) _
      (mem_boxPower.mp hz i) (congrFun e i)
    have hu i (_ : i ∈ Finset.univ) := (h i).1
    exact ⟨Finset.sum_le_sum hu,fun he => funext fun i =>
      (h i).2 ((Finset.sum_eq_sum_iff_of_le hu).mp he i (Finset.mem_univ i))⟩
  · rw [boxPower,pi_volume]
    exact pow_le_pow_left₀ hv hw _

lemma prod [IsFiniteMeasure (volume : Measure G)] [IsFiniteMeasure (volume : Measure H)]
    (h : Projects A v) (h' : Projects B w) (hg : Uniform G) (hh : Uniform H)
    (hv : 0 ≤ v) (hw : 0 ≤ w) : Projects (A ×ˢ B) (v*w) := by
  obtain ⟨M,L,hM,hL,K,hK,hk,⟨f,hf,hp⟩,hv'⟩ := h
  obtain ⟨N,R,hN,hR,D,hD,hd,⟨g,hg',hq⟩,hw'⟩ := h'
  have hn := hg N hN
  have hm := hh M hM
  refine ⟨M*N,(R*M)*(L*N),by positivity,by positivity,_,
    (hK.preimage hn.measurable).prod (hD.preimage hm.measurable),?_,
    ⟨fun x => f (N • x.1) + g (M • x.2),(hf.comp (hn.measurable.comp measurable_fst)).add
      (hg'.comp (hm.measurable.comp measurable_snd)),?_⟩,?_⟩
  · intro x hx
    exact ⟨by change (M*N) • x.1 ∈ A; rw [mul_smul]; exact hk _ hx.1,
      by change (M*N) • x.2 ∈ B; rw [mul_comm,mul_smul]; exact hd _ hx.2⟩
  · intro x hx y hy z hz e
    obtain ⟨h₁,h₂⟩ := hp _ hx.1 _ hy.1 _ hz.1
      (by rw [← smul_add,← smul_add]; exact congrArg (N • ·) (congrArg Prod.fst e))
    obtain ⟨h₃,h₄⟩ := hq _ hx.2 _ hy.2 _ hz.2
      (by rw [← smul_add,← smul_add]; exact congrArg (M • ·) (congrArg Prod.snd e))
    refine ⟨by linarith,fun he => Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst,mul_smul,h₂ (by linarith)]
    · rw [mul_comm (R*M)]
      simp only [Prod.smul_snd,mul_smul,h₄ (by linarith)]
  rw [Measure.volume_eq_prod,measureReal_prod_prod,hn.measureReal_preimage hK.nullMeasurableSet,
    hm.measureReal_preimage hD.nullMeasurableSet]
  exact mul_le_mul hv' hw' hw (hv.trans hv')

end Projects

variable [IsProbabilityMeasure (volume : Measure G)]

namespace projected

def rates (A : Set G) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Projects (boxPower n A) (r^n)}

omit [IsProbabilityMeasure (volume : Measure G)] in
lemma zero : (0:ℝ) ∈ rates A := ⟨le_rfl,1,one_pos,by rw [pow_one]; exact Projects.zero _⟩

lemma bdd (A : Set G) : BddAbove (rates A) := by
  refine ⟨1,?_⟩
  rintro r ⟨_,n,hn,_,_,_,_,K,_,_,_,hv⟩
  apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
  rw [one_pow]
  exact hv.trans (by simp)

lemma nonneg (A : Set G) : 0 ≤ projected A := le_csSup (bdd A) zero

lemma lower (hn : 0 < n) (hv : 0 ≤ v) (h : Projects (boxPower n A) (v^n)) :
    v ≤ projected A := le_csSup (bdd A) ⟨hv,n,hn,h⟩

lemma bound (hn : 0 < n) (hv : 0 ≤ v) (h : Projects (boxPower n A) v) :
    v ≤ projected A ^ n := by
  have h' : v ^ (n⁻¹ : ℝ) ≤ projected A := lower hn (by positivity)
    (by rwa [Real.rpow_inv_natCast_pow hv hn.ne'])
  exact (Real.rpow_inv_natCast_pow hv hn.ne').symm.trans_le (pow_le_pow_left₀ (by positivity) h' _)

omit [IsProbabilityMeasure (volume : Measure G)] in
lemma upper (h : ∀ r ∈ rates A, r ≤ v) : projected A ≤ v :=
  csSup_le ⟨0,zero⟩ h

lemma le_measure (hg : Uniform G) (ha : MeasurableSet A) : projected A ≤ volume.real A := by
  apply upper
  rintro r ⟨_,n,hn,h⟩
  apply le_of_pow_le_pow_left₀ hn.ne' measureReal_nonneg
  simpa only [boxPower,pi_volume] using h.upper (hg.pi n) (boxPower_meas ha n)

lemma mono {A' : Set G} (h : A ⊆ A') : projected A ≤ projected A' := by
  apply upper
  rintro r ⟨hr,n,hn,M,L,hm,hl,K,hk,hK,hf,hv⟩
  exact lower hn hr ⟨M,L,hm,hl,K,hk,fun x hx => mem_boxPower.mpr
    (fun i => h (mem_boxPower.mp (hK x hx) i)),hf,hv⟩

end projected
end Shannon
end
