module

public import Shannon.ReturnCount

@[expose] public section

/-!
# A fresh row in the joint test

In a triple through a mark the three lower spaces agree. A mark
whose lower space is missed can therefore be tested again with
the flags whose upper spaces are missed.

Write the activation rows as b and a + b. If b is active after
cutting by a, both original rows are active. This lets us use the
return estimate one rank lower while keeping both activation rows.
If the additional cut misses the upper space we can keep the
original rank. The two cases are disjoint by `separateMarks`.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial Chain Chain.Twin
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m : Finset β} {w : β → ℝ} {V : Global cap} {j : ℕ}

def absent (a : Form E) (X : Flag E) := ¬hit a X.1

lemma retryMarks (h : Marked j G L s m) (a : Form E) :
    Marked j G L (keep L s (missed a)) (keep L m (absent a)) := by
  refine ⟨h.flags.sub (subset _ _ _), fun _ i u => h.dis (kept.mp i).1 (kept.mp u).1,
    fun _ i => h.dim (kept.mp i).1, ?_⟩
  intro i u v hi hu hv e
  have old := Finset.union_subset_union (subset L s (missed a)) (subset L m (absent a))
  refine (h.pair (kept.mp hi).1 (old hu) (old hv) e).imp_right ?_
  rintro ⟨su, sv, q⟩
  exact ⟨(Finset.mem_union.mp hu).resolve_right fun x => h.dis su (kept.mp x).1,
    (Finset.mem_union.mp hv).resolve_right fun x => h.dis sv (kept.mp x).1, q⟩

lemma separateMarks (h : Marked j G L s m) (a : Form E) :
    let D := keep L s (missed a) ∪ keep L m (absent a)
    let U := keep L s (front a) ∪ keep L m (front a)
    Apart G D U (D ∪ U) := by
  intro D U i y z hi hy hz e
  have d : D ⊆ s ∪ m := Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have u : U ⊆ s ∪ m := Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have f := Finset.union_subset d u hz
  have n : ¬hit a (L i).1 := by
    rcases Finset.mem_union.mp hi with p | p
    · exact fun x => (kept.mp p).2 (x.mono (h.flags.dims (kept.mp p).1).1)
    exact (kept.mp p).2
  have b : hit a (L y).1 :=
    (Finset.mem_union.mp hy).elim (fun p => (kept.mp p).2) (fun p => (kept.mp p).2)
  have ne : (L i).1 ≠ (L y).1 := fun e => n (e.symm ▸ b)
  have same {i y z} (mi : i ∈ m) (uy : y ∈ s ∪ m) (uz : z ∈ s ∪ m) (e : Around G i y z) :
      (L i).1 = (L y).1 ∧ L y = L z := by
    rcases h.pair mi uy uz e with ⟨rfl, rfl⟩ | ⟨_, _, q⟩
    · exact ⟨rfl, rfl⟩
    exact q
  rcases Finset.mem_union.mp hi with p | p
  case inr => exact ne (same (kept.mp p).1 (u hy) f (.inl e)).1
  rcases Finset.mem_union.mp hy with q | q
  case inr =>
    have t := same (kept.mp q).1 f (d hi) (.inr (.inr e))
    exact ne (by rw [← t.2]; exact t.1.symm)
  by_cases mz : z ∈ m
  · exact ne (congrArg Prod.fst (same mz (d hi) (u hy) (.inr (.inl e))).2)
  have r : z ∈ keep L s (front a) ∨ z ∈ keep L s (missed a) := by
    rcases Finset.mem_union.mp hz with t | t
    · exact .inr ((Finset.mem_union.mp t).resolve_right fun w => mz (kept.mp w).1)
    · exact .inl ((Finset.mem_union.mp t).resolve_right fun w => mz (kept.mp w).1)
  rcases h.flags.separate e (.inr p) (.inl q) r with t | t
  · exact n (kept.mp t.1).2
  exact (kept.mp t.2.1).2 (b.mono (h.flags.dims (kept.mp q).1).1)

def simultaneous (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m : Finset β) (A : Rows E) :=
  cost V G w (keep L s (flagTwo A) ∪ keep L m (markTwo A))

lemma combine (h : Marked (j + 1) G L s m) (hg : Symm G) (hw : ∀ i, 0 ≤ w i)
    (a : Form E) (A : Rows E) :
    simultaneous V G w L (keep L s (missed a)) (keep L m (absent a)) A +
      simultaneous V G w (fun i => cut a (L i)) (keep L s (front a)) (keep L m (front a)) A ≤
    trial V G w L s m flagTwo markTwo (prepend a A) := by
  let T := keep L (keep L s (missed a)) (flagTwo A) ∪ keep L (keep L m (absent a)) (markTwo A)
  let U := keep (fun i => cut a (L i)) (keep L s (front a)) (flagTwo A) ∪
    keep (fun i => cut a (L i)) (keep L m (front a)) (markTwo A)
  have d : T ⊆ keep L s (missed a) ∪ keep L m (absent a) :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have u : U ⊆ keep L s (front a) ∪ keep L m (front a) :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have no := separateMarks h a
  refine sum_cost V hw (a := T) (b := U) (Finset.union_subset_union ?_ ?_)
    (Finset.union_subset_union ?_ ?_) hg ?_ ?_
  · intro i hi
    obtain ⟨t, x, y⟩ := kept.mp hi
    have le := le_inf (le_refl (L i).2) (miss (kept.mp t).2)
    exact kept.mpr ⟨(kept.mp t).1, x.mono le, y.mono le⟩
  · intro i hi
    obtain ⟨t, x, y⟩ := kept.mp hi
    have le := le_inf (le_refl (L i).1) (miss (kept.mp t).2)
    exact kept.mpr ⟨(kept.mp t).1, x.mono le, y.mono le⟩
  · exact fun _ t => kept.mpr ⟨(kept.mp (kept.mp t).1).1, (kept.mp t).2⟩
  · exact fun _ t => kept.mpr ⟨(kept.mp (kept.mp t).1).1, (kept.mp t).2⟩
  · exact fun _ _ _ ti tj tk e => no (d tj) (u tk) (Finset.mem_union_left _ (d ti)) (hg.rot e)
  · exact fun _ _ _ ti tj tk e => no (d tk) (u ti) (Finset.mem_union_right _ (u tj))
      (hg.rot (hg.rot e))

/-! ## A fresh row in the joint test -/

variable {k : ℕ} {g l : ℝ}

variable {z y v : ℝ}

private def Together (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (k j : ℕ) (V : Global cap) (g z : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m : Finset β⦄ ⦃w : β → ℝ⦄ ⦃n⦄,
    Marked j G L s m → Scope (some k) G L s → (∀ i, 0 ≤ w i) → 1 < n →
    g * (∑ i ∈ s, w i) + z * (∑ i ∈ m, w i) ≤
      𝔼 A : Draw E n, simultaneous V G w L s m (read A)

private lemma sharedRows (H : Bound E k V j g l) :
    Together E k (j + 1) V (amount j g l) (payout V j) := by
  intro β G L s m w n h p hw hn
  have t := (basic H (by decide : 0 ≤ 1)).terminal (by decide : 0 ≤ 1)
    h p hw (by decide : 2 < 3)
  rw [Finset.expect_sub_distrib, Fintype.expect_const, le_sub_iff_add_le] at t
  let C (a b : Form E) := cost V G w (keep L s (fun X => hit a X.2 ∧ hit b X.2) ∪
    keep L m (fun X => hit a X.1 ∧ hit b X.1))
  change _ ≤ 𝔼 A : Draw E n, C (read A 0) (read A 1)
  rw [mean_two hn C, Finset.expect_comm, ← shear (fun a b => C b a), Finset.expect_comm]
  change _ ≤ 𝔼 A : Draw E 3, trial V G w L s m (flagOne 0) (markOne 0) (read A) at t
  rw [first_row 2 (trial V G w L s m (flagOne 0) (markOne 0))] at t
  refine t.trans (mean_le fun a => ?_)
  let B (b : Form E) := cost V G w (keep L s (fun X => hit b (X.2 ⊓ a.ker)) ∪
    keep L m (fun X => hit b (X.1 ⊓ a.ker)))
  change (𝔼 A : Draw E 2, B (read A 0)) ≤ _
  rw [mean_one (by decide : 1 < 2) (by decide : 0 ≤ 1) B]
  refine mean_le fun b => ?_
  unfold B C
  rw [add_comm b a]
  have both {K : Space E} (e : hit b (K ⊓ a.ker)) : hit b K ∧ hit (a + b) K := by
    refine ⟨e.mono inf_le_left, ?_⟩
    obtain ⟨x, hx, t⟩ := hit_iff.mp e
    exact hit_iff.mpr ⟨x, hx.1, by rw [LinearMap.add_apply, t, show a x = 0 from hx.2, zero_add]⟩
  refine cost_mono _ _ _ (Finset.union_subset_union ?_ ?_)
  all_goals exact fun _ e => kept.mpr ⟨(kept.mp e).1, both (kept.mp e).2⟩

private lemma Together.next (H : Together E k j V g z) (B : Together E k (j + 1) V y v) :
    Terminal k j V (flagTwo (E := E)) markTwo
      (den j * g + dyad (j + 2) * y) (den j * z + dyad (j + 1) * v) := by
  intro β G L s m w n h p hw hn
  obtain _|n := n
  · omega
  have t : 1 < n := by omega
  rw [Finset.expect_sub_distrib, Fintype.expect_const, le_sub_iff_add_le]
  change _ ≤ 𝔼 A : Draw E (n + 1), trial V G w L s m flagTwo markTwo (read A)
  rw [first_row n (trial V G w L s m flagTwo markTwo)]
  refine le_trans (b := 𝔼 a,
    (y * (∑ i ∈ keep L s (missed a), w i) + v * (∑ i ∈ keep L m (absent a), w i) +
    (g * (∑ i ∈ keep L s (front a), w i) + z * (∑ i ∈ keep L m (front a), w i)))) ?_ ?_
  · rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_add_distrib,
      ← Finset.mul_expect, ← Finset.mul_expect, ← Finset.mul_expect, ← Finset.mul_expect,
      mass_mean w L s front (fun _ hi => prob_hit (h.flags.dims hi).2.1),
      mass_mean w L s missed (fun _ hi => prob_miss (h.flags.dims hi).2.2),
      mass_mean w L m front (fun _ hi => prob_hit (h.dim hi)),
      mass_mean w L m absent (fun _ hi => prob_miss (h.dim hi))]
    unfold den dyad
    exact le_of_eq (by ring)
  refine mean_le fun a => ?_
  have x := H (h.cut a) (p.front h.flags a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw t
  have u := B (retryMarks h a) (p.sub (subset _ _ _)) hw t
  refine (add_le_add u x).trans ?_
  rw [← Finset.expect_add_distrib]
  exact mean_le fun A => combine h (p k rfl).1 hw a (read A)

/-- Apply the return estimate at each of the two possible ranks. -/
lemma retest {x y : ℝ} (H : Bound E k V j g l) (J : Bound E k V (j + 1) x y)
    (hg : 0 ≤ g) (hl : 0 ≤ l) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Plan k (j + 1) V (flagTwo (E := E)) markTwo
      ((1 - dyad (j + 3)) * (den (j + 1) * amount j g l + dyad (j + 3) * amount (j + 1) x y))
      (den (j + 1) * payout V j + dyad (j + 2) * payout V (j + 1)) := by
  exact Twin.plan ((sharedRows H).next (sharedRows J)) (add_nonneg
    (mul_nonneg (den_pos _).le (amount_nonneg j hg hl))
      (mul_nonneg (dyad_pos _).le (amount_nonneg (j + 1) hx hy)))

end Shannon.Layer.Active.Return
