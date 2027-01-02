module

public import Shannon.Alphabet
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Simultaneous fixed points on the space of log values

Take a cluster point of orbit averages. Closed conditions on the
averages persist, so one coordinate can have a prescribed upper bound.
-/

namespace Shannon.Average
noncomputable section
open Set Finset Filter Topology

variable {I : Type*} {S : Set (I → ℝ)}

def avg (v : ℕ → I → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (n:ℝ)⁻¹ • v i

lemma eval (v : ℕ → I → ℝ) (n : ℕ) (j : I) :
    avg v n j = (∑ i ∈ range n, v i j) / n := by
  simp [avg,Finset.sum_apply,← Finset.mul_sum,div_eq_inv_mul]

lemma fixed (hc : IsCompact S) (hv : Convex ℝ S)
    (T : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ht : Continuous T)
    (v : ℕ → I → ℝ) (hm : ∀ i, v i ∈ S) (hs : ∀ i, T (v i) = v (i+1)) :
    ∃ u ∈ S, T u = u ∧ ∀ C : Set (I → ℝ), IsClosed C →
      (∀ n, 0 < n → avg v n ∈ C) → u ∈ C := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ev (C : Set (I → ℝ)) (h : ∀ n, 0 < n → avg v n ∈ C) :
      ∀ᶠ n in (U : Filter ℕ), avg v n ∈ C :=
    hu ((eventually_gt_atTop 0).mono h)
  have hmem : S ∈ Ultrafilter.map (avg v) U := by
    apply Ultrafilter.mem_map.mpr
    apply ev
    intro n hn
    exact hv.sum_mem (t := range n) (z := v) (w := fun _ => (n:ℝ)⁻¹)
      (fun _ _ => by positivity) (by simp [hn.ne']) (fun _ _ => hm _)
  obtain ⟨u,h,h'⟩ := hc.ultrafilter_le_nhds' _ hmem
  have ht' : Tendsto (avg v) (U : Filter ℕ) (𝓝 u) := by
    rw [Ultrafilter.coe_map] at h'
    exact h'
  refine ⟨u,h,?_,fun C hc h => hc.mem_of_tendsto ht' (ev C h)⟩
  have lim := (ht.tendsto u).comp ht'
  funext j
  have e : Tendsto (fun n => (T (avg v n) - avg v n) j) (U : Filter ℕ)
      (𝓝 ((T u-u) j)) := (continuous_apply j).continuousAt.tendsto.comp (lim.sub ht')
  have eq (n) : (T (avg v n) - avg v n) j = (v n j - v 0 j) / (n:ℝ) := by
    rw [Pi.sub_apply,show T (avg v n) = avg (fun i => v (i+1)) n by
      simp [avg,map_sum,hs],eval,eval,← sub_div,← sum_sub_distrib]
    rw [sum_range_sub (fun i => v i j)]
  have h₀ : Tendsto (fun n => (T (avg v n) - avg v n) j) (U : Filter ℕ) (𝓝 0) := by
    simp_rw [eq]
    obtain ⟨a,_,ha⟩ := hc.exists_isMinOn ⟨v 0,hm 0⟩ (continuous_apply j).continuousOn
    obtain ⟨b,_,hb⟩ := hc.exists_isMaxOn ⟨v 0,hm 0⟩ (continuous_apply j).continuousOn
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n : ℕ => (v n j - v 0 j) / (n:ℝ))
      (g := fun n => (a j - v 0 j) / (n:ℝ))
      (h := fun n => (b j - v 0 j) / (n:ℝ))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (fun i => div_le_div_of_nonneg_right (sub_le_sub_right (ha (hm i)) _) (by positivity))
      (fun i => div_le_div_of_nonneg_right (sub_le_sub_right (hb (hm i)) _) (by positivity))).mono_left hu
  exact sub_eq_zero.mp (tendsto_nhds_unique e h₀)

lemma simultaneous {J : Type*} (hc : IsCompact S) (hv : Convex ℝ S) (hn : S.Nonempty)
    (T : J → (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ht : ∀ j, Continuous (T j))
    (hi : ∀ j, MapsTo (T j) S S) (hm : ∀ a b, ∀ u ∈ S, T a (T b u) = T b (T a u)) :
    ∃ u ∈ S, ∀ j, T j u = u := by
  classical
  let C := fun j => {v | T j v = v}
  have hcl (j) : IsClosed (C j) := isClosed_eq (ht j) continuous_id
  have hcv (j) : Convex ℝ (C j) := by
    intro x hx y hy a b _ _ _
    change T j x = x at hx
    change T j y = y at hy
    change T j _ = _
    rw [map_add,map_smul,map_smul,hx,hy]
  suffices h : (S ∩ ⋂ j, C j).Nonempty from
    ⟨h.choose,h.choose_spec.1,fun j => mem_iInter.mp h.choose_spec.2 j⟩
  apply hc.inter_iInter_nonempty C hcl
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert j s _ ih =>
    let D := S ∩ ⋂ i ∈ s, C i
    have hd : IsCompact D := hc.inter_right (isClosed_iInter fun i => isClosed_iInter fun _ => hcl i)
    have hd' : Convex ℝ D := hv.inter (convex_iInter fun i => convex_iInter fun _ => hcv i)
    obtain ⟨x,hx⟩ := ih
    have h (i : ℕ) : (T j)^[i] x ∈ D := by
      induction i with
      | zero => exact hx
      | succ i hi' =>
        rw [Function.iterate_succ_apply']
        refine ⟨hi j hi'.1,mem_iInter₂.mpr fun a ha => ?_⟩
        change T a (T j _) = _
        rw [hm _ _ _ hi'.1,show T a _ = _ from mem_iInter₂.mp hi'.2 a ha]
    obtain ⟨u,⟨hu,hs⟩,he,_⟩ := fixed hd hd' (T j) (ht j) _ h
      (fun i => (Function.iterate_succ_apply' _ i x).symm)
    exact ⟨u,hu,by rw [Finset.set_biInter_insert]; exact ⟨he,hs⟩⟩

end
end Shannon.Average
