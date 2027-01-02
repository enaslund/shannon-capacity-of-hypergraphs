module

public import Shannon.Cube
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Physical ordered lists

Linearize the removal order, truncate to the specified cardinality,
and return an actual injective list indexed by `Fin n`.
-/

namespace Shannon
noncomputable section
open MeasureTheory

variable {m d n : ℕ}

theorem Reducible.toList (hm : Odd m) {s : Finset (Fin d → ZMod m)}
    (h : Reducible (s : Set (Fin d → ZMod m))) (hn : n ≤ s.card) :
    OrderedList m d n := by
  obtain ⟨r,hr⟩ := h.ranks (fun x y e => funext fun i => odd_cancel hm _ _ (congrFun e i))
    s (Set.Subset.refl _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := s) (by simpa)
  let a (i) := r (f i)
  let w := fun i => (f (Tuple.sort a i)).val
  have hi : Function.Injective w :=
    Subtype.val_injective.comp (f.injective.comp (Tuple.sort a).injective)
  refine ⟨w,hi,fun i j k e => ?_⟩
  rcases hr _ (f (Tuple.sort a i)).property _ (f (Tuple.sort a j)).property
      _ (f (Tuple.sort a k)).property e with h₁|h₂|⟨h₁,h₂⟩
  · exact .inl ((Tuple.monotone_sort a).reflect_lt h₁)
  · exact .inr (.inl ((Tuple.monotone_sort a).reflect_lt h₂))
  · exact .inr (.inr ⟨hi h₁,hi h₂⟩)

theorem OrderedList.bound [NeZero m] (hd : 0 < d) (h : OrderedList m d n) :
    (n : ℝ) ≤ capacity (P m) ^ d := by
  obtain ⟨w,_,hw⟩ := h
  rw [← Fintype.card_fin n]
  exact list_bound (P_diag m) hd w Fin.val (fun i j k e => hw i j k (funext e))

theorem grid_list [NeZero m] (hm : Odd m) {G : Type} [AddCommGroup G] [MeasureSpace G]
    (f : Torus d →+ G) (hf : Function.Injective f) (hp : MeasurePreserving f)
    (E : Set G) (hE : MeasurableSet E)
    (hr : ∀ {ι : Type} [Fintype ι] [Nonempty ι], ∀ w : ι → G, (∀ i, w i ∈ E) →
       ∃ j, ∀ i k, w i + w k = w j + w j → w i + w i = w k + w k) :
    OrderedList m d ⌈volume.real E * (m:ℝ)^d⌉₊ := by
  obtain ⟨t,s,hs,hn⟩ := sample_grid m (hE.preimage hp.measurable)
  rw [hp.measureReal_preimage hE.nullMeasurableSet, mul_comm] at hn
  apply Reducible.toList hm _ (Nat.ceil_le.mpr hn)
  intro F hF hne
  have : Nonempty F := hne.to_subtype
  obtain ⟨j,hj⟩ := hr (fun i : F => f (grid t i.val)) (fun i => hs _ (hF i.property))
  refine ⟨j,j.property,fun x hx z hz e => ?_⟩
  have h := hj ⟨x,hx⟩ ⟨z,hz⟩ (by simp only [← map_add]; exact congrArg f (grid_ap t e))
  simp only [← map_add] at h
  have h' := hf h
  funext i
  apply odd_cancel hm
  apply ZMod.toAddCircle_inj.mp
  have h'' := congrFun h' i
  simp only [Pi.add_apply,grid,add_add_add_comm _ (t i),add_left_inj] at h''
  rwa [map_add,map_add]

def pairMap : Torus 2 →+ Pair where
  toFun x := (x 0,x 1)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma pair_inj : Function.Injective pairMap :=
  (MeasurableEquiv.piFinTwo (fun _ => UnitAddCircle)).injective

lemma pair_preserves : MeasurePreserving pairMap :=
  volume_preserving_piFinTwo (fun _ => UnitAddCircle)

def tripleMap : Torus 3 →+ UnitAddCircle × Pair where
  toFun x := (x 0, x 1, x 2)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma triple_inj : Function.Injective tripleMap := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun t => t.2.1) h
  · exact congrArg (fun t => t.2.2) h

lemma triple_preserves : MeasurePreserving tripleMap :=
  ((MeasurePreserving.id (volume : Measure UnitAddCircle)).prod pair_preserves).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0)

theorem plane_list [NeZero m] (hm : Odd m) :
    OrderedList m 2 ⌈(17-6*Real.sqrt 2)/28 * (m:ℝ)^2⌉₊ := by
  rw [← plane_area]
  apply grid_list hm pairMap pair_inj pair_preserves _ (planeShape.measurable_region _)
  intro ι _ _ w hw
  obtain ⟨j,hj⟩ := planeShape.remove _ w hw
  exact ⟨j,fun i k e => congrArg (fun x => x+x) (hj i k e)⟩

theorem cube_list [NeZero m] (hm : Odd m) :
    OrderedList m 3 ⌈543161644601/3083246208000 * (m:ℝ)^3⌉₊ := by
  rw [← Cube.measure]
  exact grid_list hm tripleMap triple_inj triple_preserves _
    (Cube.low_open.union Cube.high_open).measurableSet Cube.remove

end
end Shannon
