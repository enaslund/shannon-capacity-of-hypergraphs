module

public import Corners.Transfer.Kronecker
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section

/-!
Adapted from TorusNote.Section in the companion 3-AP project (Apache-2.0).

# Clearing denominators

The generic coordinates generate a free abelian group. Extend its
coordinate functionals to rational-valued additive maps on the circle
by injectivity of divisible groups. Only finitely many values occur in
the construction of the torus homomorphism, so one denominator suffices.
-/

noncomputable section
namespace Corners.Transfer
open Finset

variable {n : ℕ} {θ : Torus n}

def relation (θ : Torus n) : (Fin n → ℤ) →ₗ[ℤ] UnitAddCircle :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => ∑ i, a i • θ i
      map_zero' := by simp
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib] }

lemma independent (h : DenseRange (fun j : ℤ => j • θ)) : Function.Injective (relation θ) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  change ∑ i, a i • θ i = 0 at ha
  have hzero (t : Torus n) : ∑ i, a i • t i = 0 := by
    apply DenseRange.induction_on h (p := fun t => ∑ i, a i • t i = 0) t
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro j
      simp only [Pi.smul_apply,smul_comm _ j,← Finset.smul_sum,ha,smul_zero]
  funext j
  by_contra hj
  change a j ≠ 0 at hj
  let u : UnitAddCircle := ((1/2:ℝ) : UnitAddCircle)
  have hu : u ≠ 0 := by
    intro e
    have hv := rep_coe (x := 1/2) (by constructor <;> norm_num)
    change rep u = _ at hv
    rw [e,show rep 0 = 0 by simpa using rep_coe (x := 0) (by simp)] at hv
    norm_num at hv
  obtain ⟨z,hz⟩ := DivisibleBy.surjective_smul UnitAddCircle ℤ hj u
  apply hu
  rw [← hz]
  have he := hzero (fun k => if k = j then z else 0)
  simpa [smul_ite] using he

lemma functionals (h : DenseRange (fun j : ℤ => j • θ)) :
    ∃ ψ : Fin n → (UnitAddCircle →ₗ[ℤ] ℚ), ∀ i j, ψ i (θ j) = if j = i then 1 else 0 := by
  have hinj : Module.Injective ℤ ℚ := (Module.Baer.of_divisible ℚ).injective
  let coord (i : Fin n) : (Fin n → ℤ) →ₗ[ℤ] ℚ :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun a => (a i : ℚ)
        map_zero' := by simp
        map_add' := by intros; simp }
  choose ψ hψ using fun i => hinj.out (relation θ) (independent h) (coord i)
  refine ⟨ψ,fun i j => ?_⟩
  let v (k : Fin n) : ℤ := if k = j then 1 else 0
  have he : relation θ v = θ j := by
    change ∑ k, v k • θ k = θ j
    simp [v,ite_smul]
  rw [← he,hψ]
  change (v i : ℚ) = _
  simp [v,eq_comm]

variable {ι : Type} [Fintype ι]

lemma denominators (a : ι → Fin n → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∃ m : ι → Fin n → ℤ, ∀ i j, (m i j : ℚ) = q * a i j := by
  let q := ∏ i, ∏ j, (a i j).den
  have hq : 0 < q := prod_pos (fun i _ => prod_pos (fun j _ => (a i j).den_pos))
  have hh (i : ι) (j : Fin n) : ∃ b : ℤ, (b : ℚ) = q * a i j := by
    have hd : (a i j).den ∣ q := dvd_trans
      (dvd_prod_of_mem (fun j => (a i j).den) (mem_univ j))
      (dvd_prod_of_mem (fun i => ∏ j, (a i j).den) (mem_univ i))
    obtain ⟨k,hk⟩ := hd
    refine ⟨k * (a i j).num,?_⟩
    rw [hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_comm ((a i j).den:ℚ),
      mul_assoc,Rat.den_mul_eq_num]
  choose m hm using hh
  exact ⟨q,hq,m,hm⟩

theorem torus_section (h : DenseRange (fun j : ℤ => j • θ)) {γ : UnitAddTorus ι}
    (a : Fin n → ι) (ha : ∀ j, γ (a j) = θ j) :
    ∃ (q : ℕ) (L : Torus n →+ UnitAddTorus ι), 0 < q ∧ Continuous L ∧
      (∀ t j, L t (a j) = q • t j) ∧ ∀ t, Respects γ (L t) := by
  obtain ⟨ψ,hψ⟩ := functionals h
  obtain ⟨q,hq,m,hm⟩ := denominators (fun i j => ψ j (γ i))
  let L : Torus n →+ UnitAddTorus ι :=
    { toFun := fun t i => ∑ j, m i j • t j
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [smul_add,sum_add_distrib] }
  have he (t : Torus n) (i) : L t i = ∑ j, m i j • t j := rfl
  refine ⟨q,L,hq,?_,?_,?_⟩
  · change Continuous (fun t : Torus n => fun i => ∑ j, m i j • t j)
    fun_prop
  · intro t j
    have hrow (k) : m (a j) k = if j = k then (q:ℤ) else 0 := by
      apply Rat.intCast_injective
      rw [hm,ha,hψ]
      split <;> simp
    simp [he,hrow,ite_smul]
  · intro t b hb
    have hz (j : Fin n) : ∑ i, b i * m i j = 0 := by
      have hj := congrArg (ψ j) hb
      simp only [map_sum,map_zsmul,map_zero,zsmul_eq_mul] at hj
      apply Rat.intCast_injective
      simp only [Int.cast_sum,Int.cast_mul,hm,Int.cast_zero]
      simp_rw [mul_left_comm (b _ : ℚ) (q:ℚ)]
      rw [← mul_sum,hj,mul_zero]
    simp only [he,Finset.smul_sum,smul_smul]
    rw [sum_comm]
    simp [← Finset.sum_smul,hz]

/-- The finitely many integer translates needed for a fixed accuracy. -/
theorem section_cover {γ : UnitAddTorus ι} {L : Torus n →+ UnitAddTorus ι}
    (hL : Continuous L) (h : ∀ t, Respects γ (L t)) {r : ℝ} (hr : 0 < r) :
    ∃ R : ℕ, ∀ t, ∃ j : ℤ, j ∈ Icc (-(R:ℤ)) R ∧ ‖j • γ - L t‖ < r := by
  let U (j : ℤ) := {t | ‖j • γ - L t‖ < r}
  have hopen (j : ℤ) : IsOpen (U j) := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨s,hs⟩ := (isCompact_univ (X := Torus n)).elim_finite_subcover U hopen
    (fun t _ => Set.mem_iUnion.mpr (kronecker (h t) hr))
  refine ⟨s.sup Int.natAbs,fun t => ?_⟩
  obtain ⟨j,hj,ht⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
  refine ⟨j,mem_Icc.mpr ?_,ht⟩
  have hj' := Finset.le_sup (f := Int.natAbs) hj
  omega

end Corners.Transfer
