module

public import F5Four.Own

/-! # The pressure inequality

Sum over the input b, the one or two distinguished sites, and the
remaining tags R. The sums over R will be evaluated recursively.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset Function

def avoid (s : Finset Site) : Finset Tags := {R | ∀ i ∈ s, R i = 0}

def branch (p : ℝ) (b : F) (i : Site) : ℝ :=
  (∑ R ∈ avoid {i}, solo p b R) +
  (∑ j ∈ univ.erase i, ∑ R ∈ avoid {i, j}, twin p b i j R) +
  ((∑ R ∈ avoid {i}, own p b i R) + plus p (scale i*b) + minus p (scale i*b))

def score (p : ℝ) : ℝ :=
  (4 / budget) ^ p * ∑ b ∈ univ.erase 0, ∑ i, branch p b i

private lemma avoid_one (i : Site) :
    avoid {i} = ({R | R i = 0} : Finset Tags) := by ext; simp [avoid]

private lemma single_marker (b : F) (i : Site) (f : Tags → ℝ) :
    (∑ e : Tags, if e i = b then f (clear e i) else 0) =
    ∑ R ∈ avoid {i}, f R := by
  rw [← sum_filter, avoid_one, sum_clear]

private lemma two_markers (b : F) {i j : Site} (ij : i ≠ j) (f : Tags → ℝ) :
    (∑ e : Tags, if e i = b then if e j = b then f (clear (clear e i) j) else 0 else 0) =
    ∑ R ∈ avoid {i, j}, f R := by
  have t (e : Tags) : (if e i = b then if e j = b then f (clear (clear e i) j) else 0 else 0) =
      if e i = b ∧ e j = b then f (clear (clear e i) j) else 0 := by split_ifs <;> grind
  simp only [t, ← sum_filter]
  refine sum_bij' (fun e _ => clear (clear e i) j) (fun R _ => update (update R j b) i b)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e _
    simp [avoid, clear_ne ij]
  · intro R _
    simp [update_of_ne ij.symm]
  · intro e he
    obtain ⟨a, c⟩ := (mem_filter.mp he).2
    rw [restore ((clear_ne ij.symm e).trans c), restore a]
  · intro R h
    simp [avoid] at h
    unfold clear
    rw [update_idem, update_comm ij, update_idem,
      show update R j 0 = R by rw [← h.2, update_eq_self], ← h.1, update_eq_self]

private lemma unique_marker (b : F) (i : Site) (c : ℝ) :
    (∑ e : Tags, if e i = b ∧ clear e i = 0 then c else 0) = c := by
  have t (e : Tags) : e i = b ∧ clear e i = 0 ↔ e = update (0 : Tags) i b := by
    constructor
    · rintro ⟨g, h⟩
      rw [← h, restore g]
    rintro rfl
    simp [clear, show update (0 : Tags) i 0 = 0 by exact update_eq_self _ _]
  simp [t]

private lemma all_extra (p : ℝ) (b : F) (i : Site) :
    ∑ e, extra p b e i =
      (∑ R ∈ avoid {i}, own p b i R) + plus p (scale i*b) + minus p (scale i*b) := by
  simp only [extra, sum_add_distrib, single_marker, unique_marker]

private lemma all_ordinary (p : ℝ) (b : F) :
    ∑ e, ordinary p b e = ∑ i, ((∑ R ∈ avoid {i}, solo p b R) +
      ∑ j ∈ univ.erase i, ∑ R ∈ avoid {i, j}, twin p b i j R) := by
  simp only [ordinary, loc, sum_add_distrib]
  congr 1
  · simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => single_marker _ _ _
  have r (e : Tags) (i : Site) : (univ.filter fun j => e j = b).erase i =
      (univ.erase i).filter fun j => e j = b := by ext; simp
  simp only [r, sum_filter (s := univ.erase _), sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_sum_zero]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => two_markers _ (mem_erase.mp hj).1.symm _

private lemma score_x (hp : 0 < price) (x : X) (b : F) (h : b ≠ 0) :
    ∑ i, branch price b i ≤ ∑ e, value price x b e := by
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) fun e _ => site_bound hp price_le h e x)
  rw [sum_add_distrib, all_ordinary, sum_comm (f := fun e i => extra price b e i)]
  simp only [branch, all_extra, sum_add_distrib]

private lemma score_b (hp : 0 < price) (b : F) (h : b ≠ 0) :
    5^29 * ∑ i, branch price b i ≤
      ∑ e : Tags, ∑ y : Y, ∑ x : X, mass (e, b, y, x) ^ price := by
  have r := sum_le_sum (s := univ) fun x _ => score_x hp x b h
  simp only [value, avg, ← sum_div, sum_const, nsmul_eq_mul, card_univ] at r
  rw [le_div_iff₀ (size_pos Y)] at r
  rw [sum_comm (s := univ) (t := univ) (f := fun x e =>
    ∑ y : Y, mass (e, b, y, x) ^ price)] at r
  simp only [sum_comm (β := ℝ) (s := (univ : Finset X)) (t := (univ : Finset Y))] at r
  have q : (Fintype.card X : ℝ) * size Y = 5^29 := by
    norm_num [X, Y, Plane, K, F, ZMod.card, size, Fintype.card_fun]
  rw [← q, mul_right_comm]
  exact r

theorem score_bound (hp : 0 < price) (hz : total ≤ budget) :
    5^29 * score price ≤ 4 * theta54 ^ 37 := by
  apply le_trans _ (price_bound hp hz)
  rw [score, mul_left_comm, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by have := budget_pos; positivity)
  simp only [Fintype.sum_prod_type]
  rw [sum_comm (f := fun e b => ∑ y : Y, ∑ x : X, mass (e, b, y, x) ^ price)]
  exact (sum_le_sum fun b hb => score_b hp b (mem_erase.mp hb).1).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (mass_nn _) _)

end Shannon.Four
