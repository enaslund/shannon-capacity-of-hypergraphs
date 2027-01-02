module

public import Shannon.ProjectedProducts
public import Shannon.Pooled.Witness

@[expose] public section

/-!
# Projected capacity and dyadic witnesses

The unrestricted projection definition on the full circle agrees
with the lifting definition of torus capacity. The version with
dyadic multipliers is exactly the value used in the shared recursion.
-/

namespace Shannon
open MeasureTheory Set Alphabet
noncomputable section

theorem projected.full : projected (univ : Set UnitAddCircle) = cT := by
  apply le_antisymm
  · apply upper
    rintro r ⟨_,n,hn,M,L,_,hl,K,hK,_,⟨f,hf,hp⟩,hv⟩
    have h : Potential L K f := by
      intro x hx y hy z hz e
      obtain ⟨a,b⟩ := hp x hx y hy z hz e
      exact ⟨a,fun hb => b (a.antisymm hb)⟩
    exact le_of_pow_le_pow_left₀ hn.ne' cT_pos.le (hv.trans (h.volume_le hn hl hK hf))
  apply csSup_le torusRates_nonempty
  rintro r ⟨d,q,E,hd,hq,he,h,rfl⟩
  apply projected.lower hd (by positivity)
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne']
  refine ⟨1,q,one_pos,hq,E,he,fun _ _ => mem_boxPower.mpr fun _ => mem_univ _,
    ⟨energy q,by fun_prop,?_⟩,le_rfl⟩
  intro x hx y hy z hz e
  obtain ⟨a,b⟩ := h.potential hx hy hz e
  exact ⟨a,fun he => b he.ge⟩

variable {E : Set UnitAddCircle} {r : ℝ}

lemma dyadic_le_projected (E : Set UnitAddCircle) :
    dyadicProjected E ≤ projected E := by
  apply csSup_le ⟨0,.inl rfl⟩
  rintro r (rfl|⟨hr,n,k,s,hn,K,hK,hk,hf,hv⟩)
  · exact projected.nonneg _
  exact projected.lower hn hr.le
    ⟨2^k,2^s,by positivity,by positivity,_,hK,fun x hx => mem_boxPower.mpr (hk x hx),hf,hv.le⟩

lemma dyadic_bdd (E : Set UnitAddCircle) : BddAbove {v : ℝ | v = 0 ∨ 0 < v ∧ ArcWitness E v} := by
  refine ⟨1,?_⟩
  rintro v (rfl|⟨_,n,_,_,hn,K,_,_,_,hv⟩)
  · exact zero_le_one
  apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
  rw [one_pow]
  exact hv.le.trans (by simp)

lemma dyadic_nonneg (E : Set UnitAddCircle) : 0 ≤ dyadicProjected E :=
  le_csSup (dyadic_bdd E) (.inl rfl)

lemma ArcWitness.lt (h : ArcWitness E r) (hr : 0 < r) : r < dyadicProjected E := by
  obtain ⟨n,k,s,hn,K,hK,hk,hf,hv⟩ := h
  let t := volume.real K ^ (n⁻¹ : ℝ)
  have ht : t^n = volume.real K := Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'
  have hrt : r < t :=
    lt_of_pow_lt_pow_left₀ _ (by unfold t; positivity) (hv.trans_eq ht.symm)
  obtain ⟨u,hu,hu'⟩ := exists_between hrt
  refine hu.trans_le (le_csSup (dyadic_bdd E) (.inr ⟨hr.trans hu,n,k,s,hn,K,hK,hk,hf,?_⟩))
  exact (pow_lt_pow_left₀ hu' (hr.trans hu).le hn.ne').trans_eq ht

theorem dyadic_cost (he : MeasurableSet E) :
    dyadicProjected E = @cost joint (circle E he) := by
  let _ : Policy := joint
  apply le_antisymm
  · obtain ⟨V,hv⟩ := Prices.exists_at (circle E he)
    rw [← hv]
    apply csSup_le ⟨0,.inl rfl⟩
    rintro r (rfl|⟨_,n,k,s,hn,K,hK,hk,⟨f,hf,hp⟩,hr⟩)
    · exact V.nonnegative _
    apply le_of_pow_le_pow_left₀ hn.ne' (V.nonnegative _)
    rw [← V.power_val]
    apply le_trans _ (V.bounds _).1
    rw [circle_value]
    apply hr.le.trans
    have h : Potential (2^s) K f := by
      intro x hx y hy z hz e
      obtain ⟨a,b⟩ := hp x hx y hy z hz e
      exact ⟨a,fun hb => b (a.antisymm hb)⟩
    have hm : MeasurableSet {x : Torus n | ∀ i, x i ∈ E} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => he.preimage (measurable_pi_apply i)
    apply Accepts.le (A := Alphabet.region _ hm) (E := K) (k := k)
    exact ⟨hK,hk,s,(h.separates hf).tested⟩
  by_contra! h
  have h₀ := dyadic_nonneg E
  obtain ⟨u,hu,hu'⟩ := exists_between h
  exact hu.not_ge ((ArcWitness.from_cost (h₀.trans_lt hu) hu').lt (h₀.trans_lt hu)).le

end
end Shannon
