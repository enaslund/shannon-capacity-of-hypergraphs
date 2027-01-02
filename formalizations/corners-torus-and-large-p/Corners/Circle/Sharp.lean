module

public import Corners.Circle.Halves
public import Corners.Ball.Limit

/-! # An attaining set for both lifting conditions -/

@[expose] public section
noncomputable section
namespace Corners.Halves
open Set MeasureTheory

def middle : Block 1 := {z | rep (z.1 0) + rep (z.2 0) ∈ Ico (1/2:ℝ) (3/2)}
lemma middle_meas : MeasurableSet middle := measurableSet_Ico.preimage (by fun_prop)

def H : Torus 1 := fun _ => half

private def flag (x y : ℝ) := if x+y ∈ Ico (1/2:ℝ) (3/2) then (1:ℝ) else 0

private lemma four {x y : ℝ} (hx : x ∈ Ico 0 (1/2:ℝ)) (hy : y ∈ Ico 0 (1/2:ℝ)) :
    flag x y + flag (x+1/2) y + flag x (y+1/2) + flag (x+1/2) (y+1/2) = 3 := by
  unfold flag
  simp only [mem_Ico]
  rcases hx with ⟨a,b⟩
  rcases hy with ⟨u,v⟩
  split_ifs <;> grind

private lemma turns (x : UnitAddCircle) :
    ∃ a ∈ Ico (0:ℝ) (1/2), (rep x = a ∧ rep (x+half) = a+1/2) ∨
      (rep x = a+1/2 ∧ rep (x+half) = a) := by
  rw [turn]
  obtain ⟨a,b⟩ := rep_range x
  split_ifs with h
  · exact ⟨_,⟨a,h⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rep x - 1/2,⟨by linarith,by linarith⟩,Or.inr ⟨by ring,rfl⟩⟩

lemma middle_measure : volume.real middle = 3/4 := by
  let f := middle.indicator (1 : Torus 1 × Torus 1 → ℝ)
  have a (x y : Torus 1) : f (x,y) = flag (rep (x 0)) (rep (y 0)) := by
    simp [f,indicator,middle,flag]
  have h : (fun p => f p + f (p + (H,0)) + f (p+(0,H)) + f (p+(H,H))) =
      fun _ => (3:ℝ) := by
    funext ⟨x,y⟩
    simp only [Prod.mk_add_mk,add_zero,a,Pi.add_apply,H]
    obtain ⟨u,hu,hx⟩ := turns (x 0)
    obtain ⟨v,hv,hy⟩ := turns (y 0)
    rcases hx with ⟨l,k⟩|⟨l,k⟩ <;> rcases hy with ⟨p,q⟩|⟨p,q⟩ <;>
      rw [l,k,p,q] <;> linarith only [four hu hv]
  have hf : Integrable f := (integrable_const (1:ℝ)).indicator middle_meas
  have i := hf.comp_add_right (μ := volume) (H,0)
  have j := hf.comp_add_right (μ := volume) (0,H)
  have l := hf.comp_add_right (μ := volume) (H,H)
  have m := congrArg (fun g : Torus 1 × Torus 1 → ℝ => ∫ p, g p) h
  have u : Integrable (fun p => f p + f (p+(H,0))) := hf.add i
  have v : Integrable (fun p => f p + f (p+(H,0)) + f (p+(0,H))) := u.add j
  rw [integral_add v l,integral_add u j,integral_add hf i,
    integral_add_right_eq_self,integral_add_right_eq_self,integral_add_right_eq_self,
    show (∫ p, f p) = volume.real middle from integral_indicator_one middle_meas,
    integral_const,probReal_univ,one_smul] at m
  linarith

lemma middle_steps : Steps 1 middle := by
  have e {x y : Torus 1} (h : (x,y) ∈ middle) :
      rep ((x+y) 0 - half) = rep (x 0) + rep (y 0) - 1/2 := by
    obtain ⟨u,v⟩ := h
    have a := rep_coe (x := rep (x 0)+rep (y 0)-1/2) ⟨by linarith,by linarith⟩
    rwa [AddCircle.coe_sub,AddCircle.coe_add,coe_rep,coe_rep] at a
  intro x y t _ h k i
  have u := e h
  rw [add_right_comm,add_assoc,e k] at u
  rw [Fin.fin_one_eq_zero i]
  simp only [one_smul]
  linarith

def sym {d : ℕ} (x : Torus d) (i : Fin d) := rep (x i + half)-1/2

lemma sym_lift (d) : Lift 1 (d := d) sym := by
  refine ⟨by unfold sym; fun_prop,⟨1,fun x i => ?_⟩,fun x i => ?_⟩
  · obtain ⟨a,b⟩ := rep_range (x i+half)
    unfold sym
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [sym,AddCircle.coe_sub,coe_rep,one_smul]
    exact add_sub_cancel_right _ _

lemma sym_eq (x y : UnitAddCircle) :
    rep (x+half)-1/2 + (rep (y+half)-1/2) = rep (x+y+half)-1/2 ↔
    rep (x+half)+rep (y+half) ∈ Ico (1/2:ℝ) (3/2) := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := rep_range (x+y+half)
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,b⟩
    have k := rep_coe (x := rep (x+half) + rep (y+half) - 1/2)
      ⟨by linarith,by linarith⟩
    rw [AddCircle.coe_sub,AddCircle.coe_add,coe_rep,coe_rep,
      show x+half+(y+half)-((1/2:ℝ) : UnitAddCircle) = x+y+half by unfold half; abel] at k
    rw [k]
    ring

/-- The centered cube from the introduction, including its boundary convention. -/
theorem centered_cube (d : ℕ) :
    volume.real {z : Torus d × Torus d | sym z.1 + sym z.2 = sym (z.1+z.2)} = (3/4)^d := by
  let M := (· + (H,H)) ⁻¹' middle
  have hm : MeasurableSet M := middle_meas.preimage (measurable_add_const (H,H))
  have e : {z : Torus (d*1) × Torus (d*1) | sym z.1 + sym z.2 = sym (z.1+z.2)} =
      tensor d M := by
    ext z
    rw [mem_tensor,mem_ofPred_eq,funext_iff]
    simp only [Pi.add_apply,sym,sym_eq]
    constructor
    · exact fun h i => h (finProdFinEquiv (i,0))
    · intro h j
      obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
      rw [Fin.fin_one_eq_zero k]
      exact h i
  have m : volume.real M = 3/4 :=
    ((measurePreserving_add_right volume _).measureReal_preimage
      middle_meas.nullMeasurableSet).trans middle_measure
  let F (n : ℕ) := volume.real {z : Torus n × Torus n | sym z.1 + sym z.2 = sym (z.1+z.2)}
  have h : F (d*1) = (3/4)^d :=
    (congrArg volume.real e).trans ((tensor_volume d hm).trans (congrArg (· ^ d) m))
  rw [mul_one] at h
  exact h

theorem exact_one : v₀ 1 = 3/4 ∧ v 1 = 3/4 ∧ w 1 = 3/4 := by
  have f := (sym_lift 1).1
  have a : 3/4 ≤ v₀ 1 := by
    rw [← pow_one (3/4:ℝ),← centered_cube 1]
    exact (best_spec (empty_common 1)).mp le_rfl _
      (measurableSet_eq_fun ((f.comp measurable_fst).add (f.comp measurable_snd))
        (f.comp (measurable_fst.add measurable_snd))) ⟨_,sym_lift _,fun _ _ h => h⟩
  have b := (ball_upper (d := 1) one_pos).trans_eq Ball.one_ratio
  have c := (best_spec (empty_steps 1)).mp le_rfl middle middle_meas ⟨1,one_pos,middle_steps⟩
  rw [middle_measure] at c
  exact ⟨le_antisymm ((common_le 1).trans b) a,le_antisymm b (a.trans (common_le 1)),
    le_antisymm ((best_spec (empty_steps 1)).mpr (fun _ => upper)) c⟩

end Corners.Halves
