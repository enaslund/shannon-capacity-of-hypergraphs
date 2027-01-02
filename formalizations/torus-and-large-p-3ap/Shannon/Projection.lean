module

public import Shannon.Packing

@[expose] public section

namespace Shannon
noncomputable section
open MeasureTheory Set Filter Topology
open Packing

variable {d q m : ℕ} {E : Set (Torus d)} {η r : ℝ}

lemma Separates.mono (h : Separates q E) {A} (ha : A ⊆ E) : Separates q A :=
  Staged.weaken h fun _ _ _ ⟨hx,hy,hz,e⟩ => ⟨ha hx,ha hy,ha hz,e⟩

lemma Separates.block_in (h : Separates q E) (he : MeasurableSet E)
    (hr : 0 < r) (hv : r < volume.real E) (hη : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ ∃ K : Set (Torus (n*d)), MeasurableSet K ∧
      r^n < volume.real K ∧ (∀ x ∈ K, ∀ i, groupT n d x i ∈ E) ∧ SmallSteps q η K := by
  obtain ⟨A,hA,hc,_,ha⟩ := compact_readings he (measurable_const (a := (0:ℝ))) hr.le hv
  have hR : closeOn (inside A) A := by
    have h₀ : IsClosed (A ×ˢ A ×ˢ A) := hc.isClosed.prod (hc.isClosed.prod hc.isClosed)
    unfold closeOn
    convert h₀.inter (h₀.inter <|
      isClosed_eq (f := fun p : Torus d × Torus d × Torus d => p.1+p.2.2)
        (g := fun p => p.2.1+p.2.1) (by fun_prop) (by fun_prop)) using 1
    ext p
    simp [inside,region,and_assoc]
  let S : Weak (Torus d) := fun x y _ => ‖q • (x-y)‖ < η
  have hS : IsOpen (region S) := isOpen_lt (f := fun p : Torus d × Torus d × Torus d =>
    ‖q • (p.1-p.2.1)‖) (by fun_prop) continuous_const
  have hs : Staged (inside A) S := Staged.mono (h.mono hA) (fun x y z he => by
    unfold S
    rwa [smul_sub,he,sub_self,norm_zero])
  obtain ⟨n,hn,K,hK,hh,hm,hk⟩ := amplify hs hR hS hc.measurableSet hr ha
  refine ⟨n,hn,groupT n d ⁻¹' K,hK.preimage (groupT_preserves _ _).measurable,?_,
    fun x hx i => hA (hh _ hx i),?_⟩
  · rwa [(groupT_preserves n d).measureReal_preimage hK.nullMeasurableSet]
  intro x hx y hy z hz e
  have H := hk _ hx _ hy _ hz fun i => ⟨hh _ hx i,hh _ hy i,hh _ hz i,
    congrFun (congrArg (groupT n d) e) i⟩
  apply (pi_norm_lt_iff hη).mpr
  intro j
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact (pi_norm_lt_iff hη).mp (H i) j

theorem Separates.volume_le (h : Separates q E) (hd : 0 < d) (hq : 0 < q)
    (he : MeasurableSet E) {b : ℝ} (hb : 0 < b)
    (bound : ∀ n : ℕ, 0 < n → ∀ A : Set (Torus n), MeasurableSet A →
      Lifts q A → volume.real A ≤ b^n) :
    volume.real E ≤ b^d := by
  by_contra! h₀
  obtain ⟨r,hr,hv⟩ := exists_between h₀
  suffices ht : ∀ η : ℝ, 0 < η → η < 1/2 → (1-2*η)^d * r ≤ b^d by
    have hh : Continuous (fun η : ℝ => (1-2*η)^d * r) := by fun_prop
    have h' := hh.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0) |>.tendsto
    apply hr.not_ge
    simpa using le_of_tendsto h' (mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))
      fun η hη => ht _ hη.1 hη.2)
  intro η hη hη'
  obtain ⟨n,hn,K,hK,hv',_,hs⟩ := h.block_in he ((pow_pos hb d).trans hr) hv hη
  obtain ⟨A,hA,hA',ht⟩ := hs.trim hq hK hη hη'
  apply le_of_pow_le_pow_left₀ hn.ne' (pow_pos hb d).le
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm d n]
  exact (mul_le_mul_of_nonneg_left hv'.le (pow_nonneg (by linarith) _)).trans
    (ht.trans <| bound _ (Nat.mul_pos hn hd) _ hA hA')

theorem Separates.rate (h : Separates q E) (hd : 0 < d) (hq : 0 < q)
    (he : MeasurableSet E) : volume.real E ^ (d⁻¹ : ℝ) ≤ cT := by
  apply le_of_pow_le_pow_left₀ hd.ne' cT_pos.le
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne']
  exact h.volume_le hd hq he cT_pos fun _ hn _ hA ha => ha.volume_le hn hq hA

theorem Separates.transfer [NeZero m] (h : Separates q E) (hc : q.Coprime m)
    (hd : 0 < d) (hq : 0 < q) (he : MeasurableSet E) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m := by
  have hm : 0 < m := NeZero.pos m
  have hp := one_le_capacity (P_diag m)
  have hb : 0 < capacity (P m) / m := by positivity
  apply le_of_pow_le_pow_left₀ hd.ne' hb.le
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne']
  apply h.volume_le hd hq he hb
  intro n hn A hA ha
  have hv := pow_le_pow_left₀ (by positivity) (ha.transfer hc hn hA) n
  rwa [Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'] at hv

end
end Shannon
