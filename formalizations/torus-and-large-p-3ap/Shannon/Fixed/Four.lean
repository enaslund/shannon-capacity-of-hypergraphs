module

public import Shannon.Fixed.Limit

@[expose] public section

/-! # Layers in the ternary cube modulo four -/

namespace Shannon
open Finset Filter Topology

theorem even_layer (n : ℕ) :
    ∃ S : Finset (Digits 2 n), EvenSteps S ∧ (3/4:ℝ)^n / (n+1) ≤ proportion S := by
  let D : Finset (ZMod (2^2)) := {0,1,2}
  let T := Fintype.piFinset fun _ : Fin n => D
  let ones (x : Digits 2 n) := univ.filter fun i => x i = 1
  let w (x : Digits 2 n) : Fin (n+1) := ⟨(ones x).card,Nat.lt_succ_of_le
    (by simpa using card_le_univ (ones x))⟩
  let layer (j) := T.filter fun x => w x = j
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => (layer i).card) univ_nonempty
  refine ⟨layer j,?_,?_⟩
  · intro x hx y hy z hz e
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have hz := (mem_filter.mp hz).1
    have o : ones x = ones y := by
      refine eq_of_subset_of_card_le ?_ (congrArg Fin.val (h₂.trans h₁.symm)).le
      intro i hi
      have a : ∀ u v t : ZMod (2^2), u ∈ D → v ∈ D → t ∈ D → u+t = v+v → u=1 → v=1 := by
        unfold D
        decide
      exact mem_filter.mpr ⟨mem_univ _,a _ _ _ (Fintype.mem_piFinset.mp hx i)
        (Fintype.mem_piFinset.mp hy i) (Fintype.mem_piFinset.mp hz i)
        (congrFun e i) (mem_filter.mp hi).2⟩
    have h (i : Fin n) : Even ((x-y) i) := by
      have a : ∀ u v : ZMod (2^2), u ∈ D → v ∈ D → (u = 1 ↔ v = 1) → ∃ d, u-v = d+d := by
        unfold D
        decide
      apply a _ _ (Fintype.mem_piFinset.mp hx i) (Fintype.mem_piFinset.mp hy i)
      simpa [ones] using (show i ∈ ones x ↔ i ∈ ones y by rw [o])
    choose d hd using h
    exact ⟨d,funext hd⟩
  have hs : 3^n ≤ (n+1)*(layer j).card := by
    have hs := sum_le_sum hj
    unfold layer at hs
    rw [sum_card_fiberwise_eq_card_filter] at hs
    simpa [T,Fintype.card_piFinset,show D.card = 3 by unfold D; decide,layer] using hs
  have hc : Fintype.card (Digits 2 n) = 4^n := by simp [Digits,ZMod.card]
  rw [proportion,hc,div_pow]
  push_cast
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs' : (3:ℝ)^n ≤ (n+1)*(layer j).card := by exact_mod_cast hs
  exact (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq (by ring)

theorem rhoAt_two : 3/4 ≤ rhoAt 2 := by
  have hp : 0 < rhoAt 2 := (show (0:ℝ) < 1/2 by norm_num).trans_le
    (rhoAt_one ▸ rhoAt_mono (k := 1) one_pos (by decide : 1 ≤ 2))
  by_contra! hn
  have h := (one_lt_div hp).mpr hn
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 h).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 h)
  obtain ⟨n,hn',ht⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) + 0 < 1)))).exists
  obtain ⟨S,hs,hd⟩ := even_layer n
  have h₁ : proportion S ^ (n⁻¹:ℝ) ≤ rhoAt 2 :=
    le_csSup (levels_bdd (by decide : 0 < 2)) ⟨n,hn',S,hs,rfl⟩
  have h₂ := pow_le_pow_left₀ (by unfold proportion; positivity) h₁ n
  rw [Real.rpow_inv_natCast_pow (by unfold proportion; positivity) hn'.ne'] at h₂
  simp only [pow_one,pow_zero,← add_div] at ht
  rw [div_lt_one (by positivity),div_pow,lt_div_iff₀ (by positivity),mul_comm,
    ← lt_div_iff₀ (by positivity)] at ht
  exact ht.not_ge (hd.trans h₂)

end Shannon
