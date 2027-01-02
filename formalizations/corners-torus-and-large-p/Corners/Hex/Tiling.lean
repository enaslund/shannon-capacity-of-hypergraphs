module

public import Corners.Lattice.Rate
public import Mathlib.Data.Fin.VecNotation

/-! # An exact half-open domain for the lattice i ≡ j modulo three -/

@[expose] public section
noncomputable section
namespace Corners.Hex
open Set MeasureTheory

/-- The inverse of this map sends (m,n) to (m,m-3n). -/
def L : Vec 2 ≃L[ℝ] Vec 2 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => ![x 0, (x 0-x 1)/3]
    invFun := fun x => ![x 0, x 0-3*x 1]
    left_inv := by intro x; ext i; fin_cases i <;> simp; ring
    right_inv := by intro x; ext i; fin_cases i <;> simp
    map_add' := by intros; ext i; fin_cases i <;> simp; ring
    map_smul' := by intros; ext i; fin_cases i <;> simp; ring }

def H := {x : Vec 2 | x 0 ∈ Ico (-1) 1 ∧ x 1 ∈ Ico (-1) 1 ∧ x 0 + x 1 ∈ Ico (-1) 1}

lemma diff {x y : ℝ} (h : (x : UnitAddCircle) = y) : ∃ m : ℤ, (m : ℝ) = x-y := by
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1 (x := x-y)).mp (by rw [AddCircle.coe_sub,h,sub_self])
  exact ⟨m,by simpa [zsmul_eq_mul] using hm⟩

lemma inj : InjOn (fun u => project 2 (L u)) H := by
  intro x hx y hy e
  obtain ⟨m,hm⟩ := diff (x := x 0) (y := y 0) (congrFun e 0)
  obtain ⟨n,hn⟩ := diff (x := (x 0-x 1)/3) (y := (y 0-y 1)/3) (congrFun e 1)
  simp only [H,mem_ofPred_eq,mem_Ico] at hx hy
  have h : -2 < (m:ℝ) ∧ (m:ℝ) < 2 ∧ -2 < (m:ℝ)-3*n ∧ (m:ℝ)-3*n < 2 ∧
      -2 < 2*(m:ℝ)-3*n ∧ 2*(m:ℝ)-3*n < 2 := by
    rcases hx with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩
    rcases hy with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  norm_cast at h
  have h₀ : m = 0 := by omega
  have h₁ : n = 0 := by omega
  rw [h₀,Int.cast_zero] at hm
  rw [h₁,Int.cast_zero] at hn
  ext i
  fin_cases i <;> simp <;> linarith

lemma coe_sub_int (x : ℝ) (m : ℤ) : ((x-m : ℝ) : UnitAddCircle) = x := by
  have e : ((m:ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨m,by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_sub,e,sub_zero]

lemma surj : SurjOn (fun u => project 2 (L u)) H univ := by
  intro z _
  let a := rep (z 0)
  let b := rep (z 1)
  have ha : a ∈ Ico (0:ℝ) 1 := rep_range _
  have hb : b ∈ Ico (0:ℝ) 1 := rep_range _
  have hw : ∃ n : ℤ, a-3*b+3*n ∈ Ico (-1:ℝ) 2 := by
    by_cases h : -1 ≤ a-3*b
    · exact ⟨0,by simp only [Int.cast_zero,mem_Ico]; constructor <;> linarith [ha.2,hb.1]⟩
    · exact ⟨1,by simp only [Int.cast_one,mem_Ico]; constructor <;> linarith [ha.1,hb.2]⟩
  obtain ⟨n,hn⟩ := hw
  let w := a-3*b+3*n
  have hm : ∃ m : ℤ, ![a-m,w-m] ∈ H := by
    change w ∈ Ico (-1:ℝ) 2 at hn
    simp only [mem_Ico] at ha hn
    by_cases h : a+w < 1
    · refine ⟨0,?_⟩; simp [H,mem_Ico]; grind
    · refine ⟨1,?_⟩; simp [H,mem_Ico]; grind
  obtain ⟨m,hm⟩ := hm
  refine ⟨_,hm,?_⟩
  ext i
  fin_cases i
  · change ((a-m : ℝ) : UnitAddCircle) = z 0
    rw [coe_sub_int,coe_rep]
  · change (((a-m-(w-m))/3 : ℝ) : UnitAddCircle) = z 1
    rw [show (a-m-(w-m))/3 = b-n by unfold w; ring,coe_sub_int,coe_rep]

lemma tiles : Tiles H := by
  refine ⟨L,by unfold H; measurability,⟨1,?_⟩,mapsTo_univ _ _,inj,surj⟩
  intro x hx
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  · exact abs_le.mpr ⟨hx.1.1,hx.1.2.le⟩
  · exact abs_le.mpr ⟨hx.2.1.1,hx.2.1.2.le⟩

end Corners.Hex
