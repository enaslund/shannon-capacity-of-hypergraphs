module

public import Corners.Torus
import Mathlib.Tactic.Ring

/-! # The squared distance between two representatives -/

@[expose] public section
noncomputable section
namespace Corners
open MeasureTheory Set Finset

variable {d q : ℕ} {S : Block d} {a b : Torus d → Fin d → ℝ}

def energy (a b : Torus d → Fin d → ℝ) (z : Torus d × Torus d) : ℝ :=
  ∑ i, (a z.1 i - b z.2 i)^2

theorem energy_eq {x y t : Torus d}
    (step : ∀ i, a (x+t) i - a x i = b (y+t) i - b y i) :
    energy a b (x+t,y) + energy a b (x,y+t) - 2 * energy a b (x,y) =
      2 * ∑ i, (a (x+t) i - a x i)^2 := by
  unfold energy
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have h := step i
  dsimp only
  rw [show b (y+t) i = b y i + (a (x+t) i - a x i) by linarith]
  ring

theorem energy_shell (ha : Measurable a) (hb : Measurable b) (hm : MeasurableSet S)
    (step : ∀ x y t, (x,y) ∈ S → (x+t,y) ∈ S → (x,y+t) ∈ S →
      a (x+t) - a x = b (y+t) - b y)
    {B L η : ℝ} (hl : 0 ≤ L) (hη : 0 < η) (bound : ∀ z ∈ S, energy a b z ∈ Icc B (B+L)) :
    ∃ K ⊆ S, MeasurableSet K ∧ volume.real S / (1 + L/η^2) ≤ volume.real K ∧
      ∀ x y t, (x,y) ∈ K → (x+t,y) ∈ K → (x,y+t) ∈ K →
        Real.sqrt (∑ i, (a (x+t) i - a x i)^2) < η := by
  have hf : Measurable (fun z => energy a b z - B) := by unfold energy; fun_prop
  obtain ⟨K,hs,hk,hv,hd⟩ := slab hm hf hl (sq_pos_of_pos hη)
    (fun z hz => ⟨sub_nonneg.mpr (bound z hz).1,by linarith [(bound z hz).2]⟩)
  refine ⟨K,hs,hk,(div_le_iff₀' (by positivity)).mpr hv,?_⟩
  intro x y t h₀ h₁ h₂
  have e := energy_eq (a := a) (b := b) (x := x) (y := y) (t := t)
    (fun i => congrFun (step x y t (hs h₀) (hs h₁) (hs h₂)) i)
  rw [Real.sqrt_lt (by positivity) hη.le]
  linarith only [e,hd _ h₁ _ h₀,hd _ h₂ _ h₀]

theorem energy_height (ha : Lift q a) (hb : Lift q b)
    (step : ∀ x y t, (x,y) ∈ S → (x+t,y) ∈ S → (x,y+t) ∈ S → ∀ i,
      a (x+t) i - a x i = b (y+t) i - b y i)
    {B : ℝ} (bound : ∀ z ∈ S, energy a b z ≤ B) : Height q B S := by
  have hma := ha.1
  have hmb := hb.1
  refine ⟨energy a b, by unfold energy; fun_prop,
    fun z hz => ⟨sum_nonneg (fun _ _ => sq_nonneg _),bound z hz⟩, ?_⟩
  intro x y t h₀ h₁ h₂
  rw [energy_eq (step x y t h₀ h₁ h₂)]
  let w (i) := a (x+t) i - a x i
  have hu : ‖q • t‖ ≤ Real.sqrt (∑ i, (w i)^2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have h := norm_coe_le (a (x+t) i - a x i)
    rw [AddCircle.coe_sub,ha.2.2,ha.2.2,Pi.add_apply,smul_add,add_sub_cancel_left] at h
    refine h.trans (Real.le_sqrt_of_sq_le ?_)
    rw [sq_abs]
    exact single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact mul_le_mul_of_nonneg_left
    ((Real.le_sqrt (norm_nonneg _) (by positivity)).mp hu) (by norm_num)

def canonical (q d : ℕ) (x : Torus d) (i : Fin d) : ℝ := rep (q • x i)

lemma lift_canonical (q d : ℕ) : Lift q (canonical q d) := by
  refine ⟨by unfold canonical; fun_prop, ⟨1,fun x i => ?_⟩, fun x i => coe_rep _⟩
  obtain ⟨h,h'⟩ := rep_range (q • x i)
  exact (abs_of_nonneg h).le.trans h'.le

lemma Steps.height (hs : Steps q S) : Height q d S := by
  apply energy_height (lift_canonical q d) (lift_canonical q d) hs
  intro z _
  have h (i : Fin d) (_ : i ∈ Finset.univ) :
      (canonical q d z.1 i - canonical q d z.2 i)^2 ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := rep_range (q • z.1 i)
    obtain ⟨h₃,h₄⟩ := rep_range (q • z.2 i)
    unfold canonical
    rw [← sq_abs]
    have h : |rep (q • z.1 i) - rep (q • z.2 i)| ≤ 1 :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [abs_nonneg (rep (q • z.1 i) - rep (q • z.2 i))]
  exact (sum_le_sum (g := fun _ => (1:ℝ)) h).trans (by simp)

lemma Sums.free (hs : Sums S) : FreeSteps S := by
  obtain ⟨q,a,b,c,hq,ha,hb,_,he⟩ := hs
  refine ⟨q,a,b,hq,ha,hb,fun x y t _ h₁ h₂ => ?_⟩
  have h := he (x+t) y h₁
  rw [add_right_comm, add_assoc x y t, ← he x (y+t) h₂] at h
  exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

lemma CornersLift.free (hs : CornersLift S) : FreeSteps S := by
  obtain ⟨q,hq,h⟩ := hs
  exact ⟨q,canonical q d,canonical q d,hq,lift_canonical _ _,lift_canonical _ _,
    fun x y t a b c => funext (h x y t a b c)⟩

lemma FreeSteps.height (hs : FreeSteps S) : ∃ (q : ℕ) (B : ℝ), 0 < q ∧ 0 ≤ B ∧ Height q B S := by
  obtain ⟨q,a,b,hq,ha,hb,he⟩ := hs
  obtain ⟨M,hM⟩ := ha.2.1
  obtain ⟨N,hN⟩ := hb.2.1
  refine ⟨q, d*(M+N)^2,hq, by positivity, energy_height ha hb ?_ ?_⟩
  · exact fun x y t h₀ h₁ h₂ i => congrFun (he x y t h₀ h₁ h₂) i
  · intro z _
    calc
      _ ≤ ∑ _i : Fin d, (M+N)^2 := by
        apply sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hM z.1 i) (hN z.2 i))) 2
      _ = _ := by simp

lemma Sums.height (hs : Sums S) : ∃ (q : ℕ) (B : ℝ), 0 < q ∧ 0 ≤ B ∧ Height q B S :=
  hs.free.height

lemma Common.sums (hs : Common S) : Sums S := by
  obtain ⟨a,h,e⟩ := hs
  exact ⟨1,a,a,a,one_pos,h,h,h,e⟩

end Corners
