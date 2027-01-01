module

public import Shannon.Shell

@[expose] public section

/-!
# Generic rotations

A countable basis and a small root of any prescribed displacement
give rotations with dense multiples in every finite dimension.
-/

namespace Shannon
noncomputable section
open Set TopologicalSpace Metric

variable {n q : ℕ}

def Generic (θ : Torus n) : Prop := DenseRange (fun j : ℤ => j • θ)

lemma exists_generic (n : ℕ) : ∃ θ : Torus n, Generic θ := by
  obtain ⟨B,hB,hne,hb⟩ := exists_countable_basis (Torus n)
  let hit (U : Set (Torus n)) := ⋃ j : ℤ, (fun x : Torus n => j • x) ⁻¹' U
  have ho (U) (hu : U ∈ B) : IsOpen (hit U) :=
    isOpen_iUnion fun _ => (hb.isOpen hu).preimage (by fun_prop)
  have hd (U) (hu : U ∈ B) : Dense (hit U) := by
    obtain ⟨u,hu'⟩ := nonempty_iff_ne_empty.mpr (show U ≠ ∅ from
      fun h => hne (h ▸ hu))
    rw [dense_iff_inter_open]
    rintro V hV ⟨x,hx⟩
    obtain ⟨r,hr,hv⟩ := Metric.isOpen_iff.mp hV x hx
    obtain ⟨m,hm⟩ := exists_nat_gt (1/r)
    have h₁ : (0:ℝ) < m := lt_trans (by positivity) hm
    let y := u - m • x
    let z : Torus n := fun i => ((frac (y i)/m : ℝ) : UnitAddCircle)
    have mz : m • z = y := by
      funext i
      rw [Pi.smul_apply]
      unfold z
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ h₁.ne',coe_frac]
    refine ⟨x+z,hv ?_,mem_iUnion.mpr ⟨m,?_⟩⟩
    · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
      apply (pi_norm_lt_iff hr).mpr
      intro i
      apply (norm_coe_le (frac (y i)/m)).trans_lt
      rw [abs_of_nonneg (div_nonneg (frac_range _).1 h₁.le)]
      exact (div_lt_iff₀ h₁).mpr ((frac_range _).2.trans (by linarith [(div_lt_iff₀ hr).mp hm]))
    · change (m:ℤ) • (x+z) ∈ U
      rw [natCast_zsmul,smul_add,mz]
      simpa [y] using hu'
  obtain ⟨θ,hθ⟩ := (dense_biInter_of_isOpen ho hB hd).nonempty
  refine ⟨θ,?_⟩
  rw [Generic,DenseRange,dense_iff_inter_open]
  rintro U hU ⟨u,hu⟩
  obtain ⟨V,hV,_,hvu⟩ := hb.exists_subset_of_mem_open hu hU
  obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter₂.mp hθ V hV)
  exact ⟨_,hvu hj,j,rfl⟩

lemma Generic.root {θ : Torus n} (h : Generic θ) (hq : 0 < q) :
    ∃ α : Torus n, Generic α ∧ q • α = θ := by
  obtain ⟨α,hα⟩ := DivisibleBy.surjective_smul (Torus n) ℤ (show (q:ℤ) ≠ 0 by omega) θ
  change (q:ℤ) • α = θ at hα
  rw [natCast_zsmul] at hα
  refine ⟨α,h.mono ?_,hα⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨j*q,by simp only [← hα,mul_smul,natCast_zsmul]⟩

end
end Shannon
