module

public import Corners.Lattice.Rate

/-! # Removing the boundedness restriction on measurable representatives -/

public section
noncomputable section
namespace Corners
open MeasureTheory Set Filter Topology

variable {d q : ℕ} {a b c : Torus d → Vec d} {S : Block d}

private def cut (q n : ℕ) (a : Torus d → Vec d) (x : Torus d) :=
  if ‖a x‖ ≤ n then a x else canonical q d x

private lemma cut_lift (n : ℕ) (hm : Measurable a) (h : ∀ x i, (a x i : UnitAddCircle) = q • x i) :
    Lift q (cut q n a) := by
  obtain ⟨hc,⟨M,hM⟩,he⟩ := lift_canonical q d
  refine ⟨Measurable.ite (measurableSet_le hm.norm measurable_const) hm hc,⟨max n M,?_⟩,?_⟩
  · intro x i
    unfold cut
    split
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ i).trans (by exact le_max_of_le_left (by assumption))
    · exact (hM x i).trans (le_max_right _ _)
  · intro x i
    unfold cut
    split
    · exact h _ _
    · exact he _ _

private lemma cut_bound {A : ℝ} (hS : MeasurableSet S)
    (ma : Measurable a) (mb : Measurable b) (mc : Measurable c)
    (e : ∀ x y, (x,y) ∈ S → a x + b y = c (x+y))
    (h : ∀ n : ℕ, ∀ T : Block d, MeasurableSet T →
      (∀ x y, (x,y) ∈ T → cut q n a x + cut q n b y = cut q n c (x+y)) →
        volume.real T ≤ A) : volume.real S ≤ A := by
  let f (z : Torus d × Torus d) := max ‖a z.1‖ (max ‖b z.2‖ ‖c (z.1+z.2)‖)
  let T (n : ℕ) := S ∩ {z | f z ≤ n}
  have hm : Monotone T := fun n _ h x hx =>
    ⟨hx.1,(show f x ≤ (n:ℝ) from hx.2).trans (Nat.cast_le.mpr h)⟩
  have hi : ⋃ n, T n = S := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_ge (f z)
    exact mem_iUnion.mpr ⟨n,hz,hn⟩
  have t := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [hi] at t
  apply le_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top _ S) |>.comp t)
  refine Eventually.of_forall fun n => h n (T n)
    (hS.inter (measurableSet_le (show Measurable f by unfold f; fun_prop) measurable_const)) ?_
  rintro x y ⟨hz,hz'⟩
  obtain ⟨hx,hy,hxy⟩ := show ‖a x‖ ≤ n ∧ ‖b y‖ ≤ n ∧ ‖c (x+y)‖ ≤ n by
    simpa [f] using hz'
  simpa only [cut,ite_eq_left hx,ite_eq_left hy,ite_eq_left hxy] using e x y hz

theorem without_bound (hq : 0 < q) (hm : MeasurableSet S)
    (ma : Measurable a) (mb : Measurable b) (mc : Measurable c)
    (ha : ∀ x i, (a x i : UnitAddCircle) = q • x i)
    (hb : ∀ x i, (b x i : UnitAddCircle) = q • x i)
    (hc : ∀ x i, (c x i : UnitAddCircle) = q • x i)
    (e : ∀ x y, (x,y) ∈ S → a x + b y = c (x+y)) : volume.real S ≤ v d :=
  cut_bound (q := q) hm ma mb mc e fun n T hT ht =>
    (best_spec (empty_common d).sums).mp le_rfl T hT
      ⟨q,_,_,_,hq,cut_lift n ma ha,cut_lift n mb hb,cut_lift n mc hc,ht⟩

theorem common_without_bound (hm : MeasurableSet S) (ma : Measurable a)
    (ha : ∀ x i, (a x i : UnitAddCircle) = x i)
    (e : ∀ x y, (x,y) ∈ S → a x + a y = a (x+y)) : volume.real S ≤ v₀ d :=
  cut_bound (q := 1) hm ma ma ma e fun n T hT ht =>
    (best_spec (empty_common d)).mp le_rfl T hT
      ⟨_,cut_lift n ma (fun x i => by rw [ha,one_smul]),ht⟩

end Corners
