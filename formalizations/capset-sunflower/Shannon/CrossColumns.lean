module

public import Shannon.CrossWords

@[expose] public section

/-!
# Counting the columns of a zero-sum triple

Each nonconstant column is a permutation of (0, 1, 2). Count these
six permutations separately. The column counts determine how the
supports can overlap when one word has two exceptional letters and
another has one.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators

open Twin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq

open scoped Fin.CommRing

def twos (x : Word ι) := Finset.univ.filter (x · = 2)

lemma two_count (h : twice x) : (twos x).card = 2 := by
  obtain ⟨i, k, n, p⟩ := h
  rw [show twos x = {i, k} by ext a; simp [twos, p]]
  simp [n]

lemma one_count (h : single x) : (twos x).card = 1 := by
  obtain ⟨i, p⟩ := h
  rw [show twos x = {i} by ext a; simp [twos, p]]
  simp

omit [DecidableEq ι] in
lemma residue_counts (x : Word ι) :
    res x = (((ones x).card + 2 * (twos x).card : ℕ) : Fin 3) := by
  have e (t) : x t = (if x t = 1 then 1 else 0) + 2 * (if x t = 2 then 1 else 0) :=
    (show ∀ v : Fin 3, v = (if v = 1 then 1 else 0) + 2 * (if v = 2 then 1 else 0)
      by decide) _
  unfold res ones twos
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← Finset.sum_boole, ← Finset.sum_boole,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => e t

def col (x y z : Word ι) (i j k : Fin 3) :=
  (Finset.univ.filter fun t => x t = i ∧ y t = j ∧ z t = k).card

omit [DecidableEq ι] in
lemma col.first (h : (words ι).H x y z) :
    (ones x).card = col x y z 1 1 1 + col x y z 1 0 2 + col x y z 1 2 0 := by
  simp only [ones, col, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (show ∀ i j k : Fin 3, C3 i j k → (if i = 1 then (1 : ℕ) else 0) =
    (if i = 1 ∧ j = 1 ∧ k = 1 then 1 else 0) + (if i = 1 ∧ j = 0 ∧ k = 2 then 1 else 0) +
    (if i = 1 ∧ j = 2 ∧ k = 0 then 1 else 0) by unfold C3; decide) _ _ _ (h t)

omit [DecidableEq ι] in
lemma col.second (h : (words ι).H x y z) :
    (twos x).card = col x y z 2 2 2 + col x y z 2 0 1 + col x y z 2 1 0 := by
  simp only [twos, col, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (show ∀ i j k : Fin 3, C3 i j k → (if i = 2 then (1 : ℕ) else 0) =
    (if i = 2 ∧ j = 2 ∧ k = 2 then 1 else 0) + (if i = 2 ∧ j = 0 ∧ k = 1 then 1 else 0) +
    (if i = 2 ∧ j = 1 ∧ k = 0 then 1 else 0) by unfold C3; decide) _ _ _ (h t)

omit [DecidableEq ι] in
lemma col.cyc (x y z : Word ι) (i j k : Fin 3) : col y z x j k i = col x y z i j k := by
  unfold col
  congr 1
  exact Finset.filter_congr fun t _ => by tauto

omit [DecidableEq ι] in
lemma col.pos {i j k : Fin 3} {t : ι} (a : x t = i) (b : y t = j) (c : z t = k) :
    0 < col x y z i j k :=
  Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, c⟩⟩

lemma cases_two (hx : twice x) (hy : twice y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) (f : res x = res z)
    (le : rank y ≤ rank x) :
    (rank x = (up z).val ∨ rank x = (up z).val + 3) ∧
    (rank y = rank x ∨ support y ⊆ support x) := by
  have a := col.first h
  have b := col.first (rot h)
  have c := col.first (rot (rot h))
  have d := col.second h
  have u := col.second (rot h)
  have v := col.second (rot (rot h))
  simp only [col.cyc x y z] at b u
  simp only [col.cyc x y z, col.cyc y z x] at c v
  rw [two_count hx] at d
  rw [two_count hy] at u
  rw [one_count hz] at v
  rw [residue_counts, residue_counts, two_count hx, two_count hy] at e
  rw [residue_counts, residue_counts, two_count hx, one_count hz] at f
  replace e := congrArg Fin.val e
  replace f := congrArg Fin.val f
  simp only [Fin.val_natCast] at e f
  simp only [rank, up] at le ⊢
  constructor
  · omega
  apply or_iff_not_imp_left.mpr
  intro ne t ht
  have p := (Finset.mem_filter.mp ht).2
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  intro m
  rcases (show ∀ i j k : Fin 3, C3 i j k → i = 0 → j ≠ 0 →
    (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) by unfold C3; decide) _ _ _ (h t) m p with ⟨q, r⟩ | ⟨q, r⟩
  · have := col.pos m q r
    omega
  · have := col.pos m q r
    omega

omit [DecidableEq ι] in
lemma overlap (hz : single z) (e : (words ι).H x y z) :
    ones x ⊆ support y ∨ ones y ⊆ support x := by
  obtain ⟨i, p⟩ := hz
  by_cases q : y i = 0
  · right
    intro t ht
    have h := (Finset.mem_filter.mp ht).2
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    intro m
    have w := (p t).mp ((show ∀ a b c : Fin 3, C3 a b c → a = 0 → b = 1 → c = 2 by
      unfold C3; decide) _ _ _ (e t) m h)
    exact zero_ne_one ((w ▸ q).symm.trans h)
  left
  intro t ht
  have h := (Finset.mem_filter.mp ht).2
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  intro m
  have w := (p t).mp ((show ∀ a b c : Fin 3, C3 a b c → a = 1 → b = 0 → c = 2 by
    unfold C3; decide) _ _ _ (e t) h m)
  exact q (w ▸ m)

lemma cases_one (hx : twice x) (hy : binary y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) (f : res x = res z) :
    (rank x = (up z).val + 3 ∧ support z ⊆ support x) ∨
      (rank x = (up z).val ∧ ones z = support x) := by
  rcases (joint hx hy hz h e).2 with d | ⟨d, _⟩
  · left
    have inc : support z ⊆ support x := by
      intro t ht
      have tz := (Finset.mem_filter.mp ht).2
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      intro m
      have v : y t = 1 := (show ∀ a b c : Fin 3, C3 a b c → a = 0 → b ≠ 2 → c ≠ 0 → b = 1 by
        unfold C3; decide) _ _ _ (h t) m (hy t) tz
      exact (Finset.mem_filter.mp (d (by simp [ones, v]))).2 m
    have zc : (support z).card = (ones z).card + 1 := by
      obtain ⟨i, hi⟩ := hz
      have w : support z = insert i (ones z) := by
        ext k
        simp only [support, ones, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, ← hi]
        exact (show ∀ a : Fin 3, a ≠ 0 ↔ a = 2 ∨ a = 1 by decide) _
      rw [w, Finset.card_insert_of_notMem (by simp [ones, (hi i).mpr rfl])]
    have h' : support x ⊆ support z ∪ twos x := by
      intro t ht
      have v := (Finset.mem_filter.mp ht).2
      simp only [support, twos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (show ∀ a b c : Fin 3, C3 a b c → a ≠ 0 → b ≠ 2 → c ≠ 0 ∨ a = 2 by
        unfold C3; decide) _ _ _ (h t) v (hy t)
    have a := Finset.card_le_card inc
    have b := (Finset.card_le_card h').trans (Finset.card_union_le _ _)
    rw [supp hx, zc] at a b
    rw [two_count hx] at b
    rw [residue_counts, residue_counts, two_count hx, one_count hz] at f
    replace f := congrArg Fin.val f
    simp only [Fin.val_natCast] at f
    exact ⟨by unfold rank at *; simp only [up]; omega, inc⟩
  exact .inr ⟨(supp hx).symm.trans (congrArg Finset.card d).symm, d⟩

end Shannon.Layer.Active.Chain.Cross
