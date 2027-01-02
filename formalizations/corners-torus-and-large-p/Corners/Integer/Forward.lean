module

public import Corners.Integer.Orbit
public import Corners.Ball.Limit

/-! # Both torus rates are attained on the integers -/

public section
noncomputable section
namespace Corners.Orbit
open MeasureTheory Filter Topology
variable {d n q : ℕ} {S : Block d} {δ : ℝ}

lemma shifted {f : Torus d → Fin d → ℝ} (hf : Lift q f) (ξ α : Torus d)
    {z : Fin d → ℝ} (hz : ∀ i, (z i : UnitAddCircle) = q • ξ i) :
    IntLift (q • α) (fun j => f (ξ + j • α) - z) := by
  obtain ⟨M,hM⟩ := hf.2.1
  refine ⟨⟨M + ‖z‖,fun j i => ?_⟩,fun j i => ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hM _ i) (norm_le_pi_norm z i))
  simp only [Pi.sub_apply,AddCircle.coe_sub,hf.2.2,hz,Pi.add_apply,Pi.smul_apply,smul_add,
    add_sub_cancel_left,smul_comm q]

lemma realize_sum (hS : MeasurableSet S) (hs : Sums S) (δ : ℝ) :
    ∃ (θ : Torus d) (A : Set (ℤ × ℤ)), DenseRange (fun j : ℤ => j • θ) ∧
      HasDensity A (volume.real S) ∧ IntSums θ δ A := by
  obtain ⟨q,f,g,k,hq,hf,hg,hk,he⟩ := hs
  obtain ⟨ω,ha,hd⟩ := realization hS hq
  refine ⟨_,_,hd,ha,_,_,_,shifted hf ω.1 ω.2.2 (hf.2.2 ω.1),
    shifted hg ω.2.1 ω.2.2 (hg.2.2 ω.2.1),
    shifted hk (ω.1+ω.2.1) ω.2.2 (z := f ω.1+g ω.2.1) ?_,?_⟩
  · simp [hf.2.2,hg.2.2,smul_add]
  intro r s h
  have hh := he (X r ω) (Y s ω) h
  rw [sub_add_sub_comm]
  refine congrArg (· - (f ω.1+g ω.2.1)) (hh.trans ?_)
  rw [show X r ω + Y s ω = ω.1+ω.2.1+(r+s) • ω.2.2 by
    simp only [X,Y,add_smul]; abel]

theorem sum_rate : cSum ∈ intRates @IntSums := by
  rw [sum_exact]
  refine ⟨⟨beta_pos.le,beta_le_one⟩,fun δ hδ hd => ?_⟩
  filter_upwards [eventually_gt_atTop 0,(sum_limit common_le fun _ => le_rfl).eventually
    (lt_mem_nhds (sub_lt_self _ hδ))] with d hd' hv
  obtain ⟨S,hS,hs,hv⟩ := exists_block (empty_common d).sums hd' (sub_pos.mpr hd) hv
  obtain ⟨θ,A,ht,ha,h⟩ := realize_sum hS hs δ
  exact ⟨θ,A,_,ht,ha,hv.le,h⟩

/-- Cut back to an arbitrary smaller dimension by translating a coordinate subtorus. -/
lemma reduce (hn : n ≤ d) (hS : MeasurableSet S) (hs : Small q δ S) :
    ∃ P : Block n, MeasurableSet P ∧ Small q δ P ∧ volume.real S ≤ volume.real P := by
  let e : Torus n →+ Torus d :=
    { toFun := fun x i => if h : i.val < n then x ⟨_,h⟩ else 0
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp; split <;> simp }
  have hm : Measurable e := Measurable.of_eval fun i => by
    change Measurable (fun x : Torus n => if h : i.val < n then x ⟨_,h⟩ else 0)
    by_cases he : i.val < n <;> simp [he]
    fun_prop
  let F (z : Torus n × Torus n) := (e z.1,e z.2)
  let E (w : (Torus d × Torus d) × (Torus n × Torus n)) := w.1 + F w.2
  have hF : Measurable E := by unfold E F; fun_prop
  obtain ⟨t,ht⟩ := average_sections (hS.preimage hF)
  have hc (z : Torus n × Torus n) :
      volume.real ((fun t => (t,z)) ⁻¹' (E ⁻¹' S)) = volume.real S :=
    (measurePreserving_add_right volume (F z)).measureReal_preimage hS.nullMeasurableSet
  simp_rw [hc] at ht
  simp only [integral_const, probReal_univ, one_smul] at ht
  refine ⟨_, (hS.preimage hF).preimage (measurable_const.prodMk measurable_id), ?_,ht⟩
  intro x y u h₁ h₂ h₃
  have hu := hs (t.1+e x) (t.2+e y) (e u) h₁ (by
    rw [add_assoc,← map_add]; exact h₂) (by rw [add_assoc,← map_add]; exact h₃)
  have hl : ‖q • u‖ ≤ ‖q • e u‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa [e,Fin.castLE] using norm_le_pi_norm (q • e u) (Fin.castLE hn i)
  exact hl.trans_lt hu

lemma slack {a b : ℝ} (hb : 0 < b) (h : b < a) (d : ℕ) (δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, (1+((n:ℝ)+d)/δ^2)*b^n ≤ a^d*a^n := by
  have ha := hb.trans h
  have hp : 0 ≤ b/a := by positivity
  have hl := (div_lt_one ha).mpr h
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one hp hl
  have u := tendsto_pow_const_mul_const_pow_of_lt_one 1 hp hl
  have hv : Tendsto (fun n : ℕ => (1+((n:ℝ)+d)/δ^2)*(b/a)^n) atTop (𝓝 0) := by
    have hv := t.add ((u.add (t.const_mul (d:ℝ))).div_const (δ^2))
    simp only [mul_zero,zero_add,zero_div,pow_one] at hv
    exact hv.congr' (Eventually.of_forall (fun n => by ring))
  filter_upwards [hv.eventually (gt_mem_nhds (pow_pos ha d))] with n hn
  rw [div_pow,← mul_div_assoc] at hn
  exact ((div_lt_iff₀ (pow_pos ha n)).mp hn).le

lemma large {a b : ℝ} (hb : 0 < b) (h : b < a) (ha : a ≤ 1) (hd : 0 < d)
    (hS : MeasurableSet S) (hs : Steps q S) (hv : a^d < volume.real S) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ P : Block n, MeasurableSet P ∧ Small q δ P ∧ b^n ≤ volume.real P := by
  filter_upwards [slack hb h d δ] with n hn
  let k := n/d+1
  have hk : n ≤ k*d := by
    rw [show k*d = d*(n/d)+d by unfold k; ring]
    have := Nat.mod_add_div n d
    have := Nat.mod_lt n hd
    omega
  have hl : k*d ≤ n+d := by
    rw [show k*d = n/d*d+d by unfold k; ring]
    exact Nat.add_le_add_right (Nat.div_mul_le_self n d) _
  have hal := (hb.trans h).le
  obtain ⟨K,_,hm,he,ht⟩ := (hs.height.tensor k).shell (tensor_measurable k hS) (by positivity) hδ
  rw [tensor_volume k hS,← Nat.cast_mul] at he
  obtain ⟨P,hP,hq,hv'⟩ := reduce hk hm ht
  refine ⟨P,hP,hq,le_of_mul_le_mul_left (hn.trans ?_) (by positivity)⟩
  calc
    _ = a^(n+d) := by rw [pow_add,mul_comm]
    _ ≤ a^(k*d) := pow_le_pow_of_le_one hal ha hl
    _ ≤ volume.real S ^ k := by rw [mul_comm,pow_mul]; gcongr
    _ ≤ _ := he.trans (by gcongr; exact_mod_cast hl)

theorem corner_rate : cLift ∈ intRates @IntSteps := by
  have hc := lift_le_one
  refine ⟨⟨cLift_nonneg,hc⟩,fun δ hδ hd => ?_⟩
  obtain ⟨a,hb,ha⟩ := exists_between (sub_lt_self cLift hδ)
  have hp := sub_pos.mpr hd
  obtain ⟨d,q,S,hd',hq,hS,hs,hv⟩ := exists_steps (hp.trans hb) ha
  filter_upwards [large hp hb (ha.le.trans hc) hd' hS hs hv hδ] with n hn
  obtain ⟨P,hP,hstep,hv⟩ := hn
  obtain ⟨ω,ha,he⟩ := realization hP hq
  refine ⟨_,_,_,he,ha,hv,?_⟩
  intro r s j hr hs ht
  have h := hstep (X r ω) (Y s ω) (j • ω.2.2) hr (by
    simpa only [visit,Set.mem_ofPred_eq,X,add_smul,add_assoc] using hs) (by
    simpa only [visit,Set.mem_ofPred_eq,Y,add_smul,add_assoc] using ht)
  rwa [smul_comm j]

end Corners.Orbit
