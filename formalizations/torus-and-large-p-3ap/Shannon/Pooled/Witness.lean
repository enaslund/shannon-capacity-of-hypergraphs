module

public import Shannon.Pooled.Cube
public import Shannon.Witnesses

@[expose] public section

/-! # Keeping a specified support when converting several measurements into one -/

namespace Shannon
noncomputable section
open Set MeasureTheory Filter Topology Packing

variable {d q : ℕ} {E : Set (Torus d)} {η r : ℝ}

theorem Separates.restrict_power (h : Separates q E) (he : MeasurableSet E)
    (hq : 0 < q) (hr : 0 < r) (hv : r < volume.real E) :
    ∃ n : ℕ, 0 < n ∧ ∃ K : Set (Torus (n*d)), MeasurableSet K ∧
      (∀ x ∈ K, ∀ i, groupT n d x i ∈ E) ∧
      (∃ f, Measurable f ∧ Potential q K f) ∧ r^n < volume.real K := by
  obtain ⟨u,hu,hu'⟩ := exists_between hv
  have hc : Continuous (fun t : ℝ => (1-2*t)^d*u) := by fun_prop
  have hv' := hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  have hv₀ := hv'.eventually (lt_mem_nhds (by simpa using hu : r < (1-2*0)^d*u))
  obtain ⟨t,ht,ht'⟩ := (hv₀.and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))).exists
  obtain ⟨n,hn,K,hK,hvK,hke,hs⟩ := h.block_in he (hr.trans hu) hu' ht'.1
  obtain ⟨A,z,ha,hl,hz,hA⟩ := hs.trim_in hq hK ht'.1 ht'.2
  let B := (· - z) ⁻¹' A
  have hm : MeasurePreserving (· - z) := measurePreserving_sub_right volume z
  refine ⟨n,hn,B,ha.preimage hm.measurable,?_,⟨energy q ∘ (· - z),by fun_prop,?_⟩,?_⟩
  · exact fun x hx => hke x (by simpa [add_comm] using hz _ hx)
  · intro x hx y hy w hw ew
    obtain ⟨a,b⟩ := hl.potential hx hy hw (by
      change x-z+(w-z)=y-z+(y-z)
      rw [sub_add_sub_comm,sub_add_sub_comm y,ew])
    exact ⟨a,fun h => by simpa only [smul_sub,sub_left_inj] using b h⟩
  rw [show volume.real B = volume.real A from hm.measureReal_preimage ha.nullMeasurableSet]
  apply lt_of_lt_of_le _ hA
  rw [pow_mul' (1-2*t) n d]
  exact (pow_lt_pow_left₀ ht hr.le hn.ne').trans_le (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hvK.le (by
      exact pow_nonneg (pow_nonneg (by linarith [ht'.2]) _) _))

open Alphabet

lemma ArcWitness.from_cost {B : Set UnitAddCircle} {hb : MeasurableSet B}
    (hr : 0 < r) (h : r < @Alphabet.cost joint (circle B hb)) :
    ArcWitness B r := by
  obtain ⟨d,k,s,hd,E,hE,hk,hs,hv⟩ := circle_witness hr h
  obtain ⟨n,hn,K,hK,hu,⟨f,hf,hp⟩,h⟩ :=
    hs.restrict_power hE (by positivity) (pow_pos hr d) hv
  refine ⟨n*d,k,s,Nat.mul_pos hn hd,K,hK,?_,⟨f,hf,?_⟩,?_⟩
  · intro x hx i
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact hk _ (hu _ hx i) j
  · intro x hx y hy z hz e
    obtain ⟨a,b⟩ := hp hx hy hz e
    exact ⟨a,fun e => b e.ge⟩
  rwa [pow_mul']

namespace IntervalWitness
variable {e : ℝ}

lemma from_cost (hr : 0 < r) (h : r < @Alphabet.cost joint (interval e)) :
    IntervalWitness e r := by
  have he : interval e = circle (band (-e) 1) (band_open _ _).measurableSet := by
    simp [interval,cut,full,circle,(band_open (-e) 1).measurableSet]
  rw [he] at h
  exact ArcWitness.from_cost hr h

theorem linear (he : 0 < e) (hs : e ≤ 0.4) :
    IntervalWitness e ((1+0.091*e)/2) :=
  from_cost (by positivity) (torus_interval (regime := joint) he hs)

theorem pooled (he : 0 < e) (hs : e ≤ 1/4) :
    IntervalWitness e ((1+pooledGain e)/2) := by
  apply from_cost (by unfold pooledGain; positivity)
  obtain ⟨V,hV⟩ := Prices.exists_at (regime := joint) (interval e)
  linarith [Probe.Pooled.bound (regime := joint) V he hs]

theorem cube : IntervalWitness 0.18 0.51233 := by
  apply from_cost (by norm_num)
  obtain ⟨V,hV⟩ := Prices.exists_at (regime := joint) (interval 0.18)
  linarith [Probe.Pooled.cube_gain (regime := joint) V]

end IntervalWitness
end
end Shannon
