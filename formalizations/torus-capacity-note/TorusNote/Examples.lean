module

public import TorusNote.Asymptotic
public import TorusNote.Finite

@[expose] public section

/-!
## Half-open boxes and odd multipliers

The endpoints are specified explicitly since the lifting condition
holds for every triple, including triples in a null subset.
-/

noncomputable section
namespace TorusNote
open Shannon MeasureTheory Set

variable {d q : ℕ} {S : Set (Torus d)}

def halfOpen (q d : ℕ) : Set (Torus d) :=
  univ.pi (fun _ => (fun x => q • x) ⁻¹' {x | frac x < 1/2})

lemma halfOpen_measurable (q d : ℕ) : MeasurableSet (halfOpen q d) :=
  MeasurableSet.univ_pi fun _ => (measurableSet_lt measurable_frac measurable_const).preimage
    (by fun_prop)

lemma halfOpen_volume (hq : 0 < q) (d : ℕ) :
    volume.real (halfOpen q d) = (1/2:ℝ)^d := by
  let I := {x | frac x < 1/2}
  have hm : MeasurableSet I := measurableSet_lt measurable_frac measurable_const
  have hv : volume.real I = 1/2 := by
    have he (r : ℝ) (hr : r ∈ Ioo 0 (0+2)) : angle r ∈ I ↔ r < 1 := by
      change frac (angle r) < 1/2 ↔ _
      rw [angle_apply,frac_coe (by constructor <;> linarith [hr.1,hr.2])]
      constructor <;> intro h <;> linarith
    rw [← integral_indicator_one hm,
      integrate_angle _ (fun _ => 1) (by norm_num : (1:ℝ) ≤ 0+2)
        (fun r hr => by simp [indicator,he r hr]),setIntegral_const,
      smul_eq_mul,mul_one,measureReal_def,Real.volume_Ioo]
    norm_num
  rw [halfOpen,pi_volume,(nsmul_preserves hq).measureReal_preimage hm.nullMeasurableSet,hv]

lemma halfOpen_lifts (q d : ℕ) : Lifts q (halfOpen q d) := by
  intro x hx y hy z hz h i
  have part (u : Torus d) (hu : u ∈ halfOpen q d) : frac (q • u i) < 1/2 :=
    hu i (mem_univ _)
  have sum_mem (a b : Torus d) (ha : a ∈ halfOpen q d) (hb : b ∈ halfOpen q d) :
      frac (q • a i) + frac (q • b i) ∈ Ico (0:ℝ) (0+1) :=
    ⟨add_nonneg (frac_range _).1 (frac_range _).1, by linarith [part a ha,part b hb]⟩
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ))
    (sum_mem x z hx hz) (sum_mem y y hy hy)).mp
  rw [AddCircle.coe_add,AddCircle.coe_add,coe_frac,coe_frac,coe_frac,← smul_add,← smul_add]
  exact congrArg (q • ·) (congrFun h i)

theorem half_interval :
    MeasurableSet (halfOpen 1 1) ∧ Lifts 1 (halfOpen 1 1) ∧
      rate (halfOpen 1 1) = 1/2 ∧ coefficient (rate (halfOpen 1 1)) = 2 * Real.sqrt 2 := by
  have hr : rate (halfOpen 1 1) = 1/2 := by simp [rate,halfOpen_volume one_pos]
  exact ⟨halfOpen_measurable _ _,halfOpen_lifts _ _,hr,hr.symm ▸ coefficient_half⟩

theorem odd_fibre (hq : Odd q) (h : Lifts q S) {x y} (hx : x ∈ S) (hy : y ∈ S)
    (he : x+x = y+y) : x = y := by
  have hxy := doubled_fibre h hx hy he
  obtain ⟨k,rfl⟩ := hq
  rw [mul_comm 2,add_smul,add_smul,one_smul,one_smul,mul_smul,mul_smul,
    two_smul,two_smul,he] at hxy
  exact add_left_cancel hxy

theorem even_of_improvement (hd : 0 < d) (hS : MeasurableSet S)
    (h : Lifts q S) (hr : 1/2 < rate S) : Even q := by
  by_contra hn
  have ho := odd_multiplier (Nat.not_even_iff_odd.mp hn) hS h
  rw [← rate_pow hd S] at ho
  exact hr.not_ge (le_of_pow_le_pow_left₀ hd.ne' (by norm_num) ho)

theorem energy_range (hd : 0 < d) (q : ℕ) (x : Torus d) :
    energy q x ∈ Ico 0 (d:ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine ⟨energy_nonneg _ _,?_⟩
  have h (i : Fin d) (_ : i ∈ Finset.univ) : frac (q • x i)^2 < 1 := by
    obtain ⟨ha,hb⟩ := frac_range (q • x i)
    nlinarith
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty h).trans_eq (by simp)

/-- The explicit padding in the note, with s extra half-open coordinates. -/
theorem padded_layer (hd : 0 < d) (hq : 0 < q) (hS : MeasurableSet S) (h : Lifts q S)
    (k s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ P ⊆ splitT (k*d) s ⁻¹' (tensor k S ×ˢ halfOpen q s), MeasurableSet P ∧
      rate S ^ (k*d) * (1/2:ℝ)^s / (1 + (↑(k*d+s):ℝ) / η^2) ≤ volume.real P ∧
      SmallSteps q η P := by
  have hm := ((tensor_measurable k hS).prod (halfOpen_measurable q s)).preimage
    (splitT_preserves (k*d) s).measurable
  obtain ⟨P,hP,hM,hv,hs⟩ := ((h.tensor k).product (halfOpen_lifts q s)).shell hm hη
  rw [product_volume (tensor_measurable k hS) (halfOpen_measurable q s),
    tensor_volume k hS,halfOpen_volume hq] at hv
  refine ⟨P,hP,hM,?_,hs⟩
  rw [div_le_iff₀ (by positivity),mul_comm (volume.real P),
    show rate S ^ (k*d) = volume.real S ^ k by rw [Nat.mul_comm,pow_mul,rate_pow hd]]
  exact hv

end TorusNote
