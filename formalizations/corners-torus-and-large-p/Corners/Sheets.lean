module

public import Corners.Chart

/-! # Keeping the kernel of a torus dilation -/

@[expose] public section
noncomputable section
namespace Corners
open Set MeasureTheory

/-- The label lost by multiplying a torus coordinate by q. -/
def labels (d q : ℕ) : AddSubgroup (Torus d) where
  carrier := {x | q • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro a b ha hb
    change q • a = 0 at ha
    change q • b = 0 at hb
    change q • (a+b) = 0
    rw [smul_add,ha,hb,add_zero]
  neg_mem' := by
    intro a ha
    change q • a = 0 at ha
    change q • (-a) = 0
    rw [smul_neg,ha,neg_zero]

instance labelsFinite (d q : ℕ) [NeZero q] : Fintype (labels d q) := by
  have h : (labels d q : Set (Torus d)).Finite :=
    (Set.Finite.pi' (fun _ : Fin d => AddCircle.finite_torsion (1:ℝ) (NeZero.pos q))).subset
      (fun _ hx i => congrFun (show q • _ = (0 : Torus d) from hx) i)
  exact h.fintype

variable {d q : ℕ} {a b c : Torus d → Vec d} {S : Block d}

def sheet (a : Torus d → Vec d) (i : labels d q) : Set (Vec d) :=
  {u | (q : ℝ)⁻¹ • a (project d u + i) = u}

def part (a : Torus d → Vec d) (i : labels d q) : Set (Torus d) :=
  (fun u => project d u + i) '' sheet a i

lemma inj_sheet (a : Torus d → Vec d) (i : labels d q) : InjOn (project d) (sheet a i) := by
  intro u hu v hv he
  change (q : ℝ)⁻¹ • a (project d u + i) = u at hu
  rw [he] at hu
  exact hu.symm.trans hv

lemma Lift.sheet_meas (ha : Lift q a) (i : labels d q) : MeasurableSet (sheet a i) :=
  measurableSet_eq_fun
    (by have hm := ha.1; fun_prop) measurable_id

lemma Lift.part_meas (ha : Lift q a) (i : labels d q) : MeasurableSet (part a i) :=
  chart_image _ (ha.sheet_meas i)

lemma Lift.volume_sheet (ha : Lift q a) (i : labels d q) :
    volume (sheet a i) = volume (part a i) :=
  chart_volume _ (ha.sheet_meas i) (inj_sheet _ _)

lemma Lift.sheet_finite (ha : Lift q a) (i : labels d q) : volume (sheet a i) ≠ ⊤ := by
  rw [ha.volume_sheet i]
  exact measure_ne_top _ _

lemma part_iff {x : Torus d} {i : labels d q} :
    x ∈ part a i ↔ project d ((q:ℝ)⁻¹ • a x) + i = x := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    dsimp only
    rw [show (q:ℝ)⁻¹ • a (project d u + i) = u from hu]
  · intro e
    exact ⟨(q:ℝ)⁻¹ • a x, by unfold sheet; simp only [mem_ofPred_eq,e], e⟩

variable [NeZero q]

def index (ha : Lift q a) (x : Torus d) : labels d q :=
  ⟨x - project d ((q : ℝ)⁻¹ • a x), by
    change q • (x - project d ((q : ℝ)⁻¹ • a x)) = 0
    have h : project d (a x) = q • x := funext (ha.2.2 x)
    rw [smul_sub,← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ q ((q:ℝ)⁻¹ • a x),
      smul_inv_smul₀ (by exact_mod_cast NeZero.ne q : (q:ℝ) ≠ 0), h, sub_self]⟩

lemma index_mem (ha : Lift q a) (x : Torus d) : x ∈ part a (index ha x) :=
  part_iff.mpr (add_sub_cancel _ _)

lemma Lift.sheet_total (ha : Lift q a) :
    ∑ i : labels d q, volume.real (sheet a i) = 1 := by
  have hd : Pairwise (Function.onFun Disjoint (part a (q := q))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij
      (Subtype.ext (add_left_cancel ((part_iff.mp hi).trans (part_iff.mp hj).symm)))
  have he : ⋃ i : labels d q, part a i = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨_,index_mem ha x⟩
  simp_rw [measureReal_def, ha.volume_sheet]
  change ∑ i : labels d q, volume.real (part a i) = 1
  rw [← measureReal_iUnion_fintype hd ha.part_meas,he]
  simp

omit [NeZero q] in
lemma sum_on_sheet (he : ∀ x y, (x,y) ∈ S → a x + b y = c (x+y)) {i j : labels d q}
    {u v : Vec d} (hu : u ∈ sheet a i) (hv : v ∈ sheet b j)
    (h : (project d u + i,project d v + j) ∈ S) : u+v ∈ sheet c (i+j) := by
  change (q:ℝ)⁻¹ • c (project d (u+v) + (↑i + ↑j)) = u+v
  rw [map_add, add_add_add_comm, ← he _ _ h, smul_add]
  exact congrArg₂ (· + ·) hu hv

end Corners
