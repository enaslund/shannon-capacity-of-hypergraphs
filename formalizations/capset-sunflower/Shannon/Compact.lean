module

public import Shannon.WeightedGrowth
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# One simultaneous choice on all finite weighted alphabets

The slope argument gives values for a finite family containing the target.
To combine several such requirements, apply it to the union of the families.
Compactness of the product of the price intervals then gives a single
valuation satisfying every closed relation that holds on finite families.
-/

noncomputable section

namespace Shannon.Tensor
open Set Slopes Real

/-- A finite weighted alphabet with at least one positive weight. -/
abbrev Graph := {G : Weighted // ∃ a, 0 < G.mass a}

def massSum (g : Graph) : ℝ := ∑ i, (g.val.mass i : ℝ)

def box : Set (Graph → ℝ) := {v | ∀ g, v g ∈ Icc 0 (massSum g)}

theorem box_compact : IsCompact box :=
  isCompact_pi_infinite fun _ => isCompact_Icc

def underlying {n : ℕ} (X : Fin n → Graph) (i : Fin n) : Weighted := (X i).val

theorem positive {n : ℕ} (X : Fin n → Graph) : Positive (underlying X) := fun i => (X i).2

abbrev Price {n : ℕ} (X : Fin n → Graph) (t : Fin n) :=
  (growth (underlying X) (positive X)).Limit t

/-- Extend the values of an arbitrary finite family to the whole space
without constraining any other coordinates. -/
def localPrices (T : Graph) (s : Finset Graph) : Set (Graph → ℝ) :=
  {v | ∃ (n : ℕ) (X : Fin n → Graph) (t : Fin n) (A : Price X t),
    X t = T ∧ (∀ g ∈ s, ∃ i, X i = g) ∧ ∀ i, v (X i) = A.value i}

theorem local_bound {n : ℕ} {X : Fin n → Graph} {t : Fin n} (A : Price X t) (i : Fin n) :
    A.value i ∈ Icc 0 (massSum (X i)) := by
  have hp := total_pos (positive X) (e i)
  have he : total (underlying X) (e i) = massSum (X i) := by
    simp [total, e, Pi.single_apply, massSum, underlying]
    rfl
  have hb := (A.sandwich i).2
  change A.L i ≤ logb 2 (total (underlying X) (e i)) at hb
  refine ⟨rpow_nonneg (by norm_num) _, ?_⟩
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb).trans_eq ?_
  rw [rpow_logb (by norm_num) (by norm_num) hp, he]

theorem finite_prices (T : Graph) (s : Finset Graph) :
    (box ∩ localPrices T s).Nonempty := by
  classical
  let U := insert T s
  let D := Fintype.equivFin {g : Graph // g ∈ U}
  let X := fun i => (D.symm i).val
  let t := D ⟨T, Finset.mem_insert_self _ _⟩
  obtain ⟨A⟩ := simultaneous (positive X) t
  let v : Graph → ℝ := fun g => if h : g ∈ U then A.value (D ⟨g, h⟩) else 0
  have he (i) : v (X i) = A.value i := by
    simp [v, X, (D.symm i).property]
  have mem (g) (h : g ∈ U) : X (D ⟨g, h⟩) = g := by simp [X]
  refine ⟨v, ?_, _, X, t, A, mem _ _, ?_, he⟩
  · intro g
    by_cases hg : g ∈ U
    · rw [← mem g hg, he]
      exact local_bound A _
    · simp only [v, dite_eq_right hg, mem_Icc, le_refl, true_and]
      unfold massSum
      exact Finset.sum_nonneg fun _ _ => by positivity
  · exact fun g hg => ⟨_, mem g (Finset.mem_insert_of_mem hg)⟩

/-- A valuation that can be approximated on every finite family by
exponentiating simultaneous limiting slopes at the same target. -/
structure Global (T : Graph) where
  val : Graph → ℝ
  bounds : val ∈ box
  approx : ∀ s, val ∈ closure (localPrices T s)

theorem global_exists (T : Graph) : Nonempty (Global T) := by
  classical
  have h := box_compact.inter_iInter_nonempty (fun s => closure (localPrices T s))
    (fun _ => isClosed_closure)
  suffices hz : (box ∩ ⋂ s, closure (localPrices T s)).Nonempty by
    obtain ⟨v, hv, hv'⟩ := hz
    exact ⟨⟨v, hv, mem_iInter.mp hv'⟩⟩
  apply h
  intro S
  obtain ⟨v, hv, hv'⟩ := finite_prices T (S.biUnion id)
  refine ⟨v, hv, mem_iInter.mpr fun s => mem_iInter.mpr fun hs => subset_closure ?_⟩
  obtain ⟨n, X, t, A, ht, hcover, he⟩ := hv'
  exact ⟨n, X, t, A, ht, fun g hg => hcover g (Finset.mem_biUnion.mpr ⟨s, hs, hg⟩), he⟩

namespace Global
variable {T : Graph} (V : Global T)

theorem closed {P : (Graph → ℝ) → Prop} (s : Finset Graph) (hc : IsClosed {v | P v})
    (h : ∀ v ∈ localPrices T s, P v) : P V.val :=
  closure_minimal (show localPrices T s ⊆ {v | P v} from fun v => h v) hc (V.approx s)

theorem exact_unweighted (hu : ∀ x, T.val.mass x = 1) : V.val T = capacity T.val.H := by
  refine V.closed (P := fun v => v T = capacity T.val.H) ∅
    (isClosed_eq (continuous_apply _) continuous_const) ?_
  rintro v ⟨n, X, t, A, rfl, _, he⟩
  rw [he]
  exact exact_target (positive X) hu A

theorem multiply (g h k : Graph) (hk : k.val = g.val.prod h.val) :
    V.val k = V.val g * V.val h := by
  classical
  refine V.closed (P := fun v => v k = v g * v h) {g, h, k}
    (isClosed_eq (continuous_apply _) (by fun_prop)) ?_
  rintro v ⟨n, X, t, A, _, mem, he⟩
  obtain ⟨i, rfl⟩ := mem g (by simp)
  obtain ⟨j, rfl⟩ := mem h (by simp)
  obtain ⟨l, rfl⟩ := mem k (by simp)
  rw [he, he, he]
  exact product (positive X) A i j l hk

theorem transport (g h : Graph) (r : Weighted.Reading g.val h.val) : V.val g ≤ V.val h := by
  classical
  refine V.closed (P := fun v => v g ≤ v h) {g, h}
    (isClosed_le (continuous_apply _) (continuous_apply _)) ?_
  rintro v ⟨n, X, t, A, _, mem, he⟩
  obtain ⟨i, rfl⟩ := mem g (by simp)
  obtain ⟨j, rfl⟩ := mem h (by simp)
  rw [he, he]
  exact reading (positive X) A i j r

/-- Domination for arbitrary positive length and arbitrary vertex weights. -/
theorem code_bound (g : Graph) {m : ℕ} (hm : 0 < m) {κ : Type} [Fintype κ]
    (w : κ → Fin m → g.val.Letter) (hw : IsCode g.val.H w) :
    ∑ i, ∏ j, (g.val.mass (w i j) : ℝ) ≤ V.val g ^ m := by
  classical
  refine V.closed (P := fun v => ∑ i, ∏ j, (g.val.mass (w i j) : ℝ) ≤ v g ^ m)
    {g} (isClosed_le continuous_const (by fun_prop)) ?_
  rintro v ⟨n, X, t, A, _, mem, he⟩
  obtain ⟨l, rfl⟩ := mem g (by simp)
  rw [he, Growth.Limit.value, ← Real.rpow_mul_natCast (by norm_num)]
  let C := packCode (X := underlying X) (t := l) (w := w) hw
  have h := mass_bound hm C
  have h' : C.mass = ∑ i, ∏ j, ((X l).val.mass (w i j) : ℝ) := by
    change (∑ i, weight (underlying X) (pack (t := l) (w i))) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [weight_unpack, unpack_pack (X := underlying X) (t := l) (w i)]
    rfl
  rw [h'] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (A.sandwich l).1 (by positivity)))

theorem singleton (g : Graph) (x : g.val.Letter) :
    (g.val.mass x : ℝ) ≤ V.val g := by
  simpa using V.code_bound g (m := 1) (by decide) (fun (_ : Unit) _ => x)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)

theorem pos (g : Graph) : 0 < V.val g := by
  obtain ⟨a, ha⟩ := g.2
  exact lt_of_lt_of_le (by exact_mod_cast ha) (V.singleton g a)

end Global
end Shannon.Tensor
