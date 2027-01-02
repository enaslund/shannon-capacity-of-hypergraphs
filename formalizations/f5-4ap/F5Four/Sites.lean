module

public import F5Four.Average
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen

/-! # Bookkeeping for one or two distinguished sites -/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset Function

def loc (e : Tags) (b : F) := univ.filter fun i => e i = b

@[simp] lemma mem_loc {i : Site} {e : Tags} {b : F} : i ∈ loc e b ↔ e i = b := by
  simp [loc]

@[simp] lemma mem_supp {i : Site} {e : Tags} : i ∈ supp e ↔ e i ≠ 0 := by simp [supp]

lemma mem_alpha {e : Tags} {b : F} :
    b ∈ alphabet e ↔ b ≠ 0 ∧ ∃ i, e i = b := by
  simp [alphabet]
  grind

def clear (e : Tags) (i : Site) : Tags := update e i 0

@[simp] lemma clear_self (e : Tags) (i : Site) : clear e i i = 0 := update_self _ _ _

lemma clear_ne {i j : Site} (h : j ≠ i) (e : Tags) : clear e i j = e j :=
  update_of_ne h _ _

lemma clear_restore (e : Tags) (i : Site) : update (clear e i) i (e i) = e := by simp [clear]

lemma restore {e : Tags} {i : Site} {a : F} (h : e i = a) : update (clear e i) i a = e := by
  rw [← h, clear_restore]

lemma clear_loc {e : Tags} {i : Site} {b : F} (h : b ≠ 0) :
    loc (clear e i) b = (loc e b).erase i := by
  ext j
  by_cases t : j = i
  · subst j; simp [Ne.symm h]
  simp [clear_ne t, t]

lemma supp_set {R : Tags} {i : Site} {t : F} (h : t ≠ 0) :
    supp (update R i t) = insert i (supp R) := by
  ext j
  by_cases e : j = i
  · subst j; simp [h]
  simp [e, update_of_ne]

lemma alpha_set {R : Tags} {i : Site} {t : F} (hi : R i = 0) (h : t ≠ 0) :
    alphabet (update R i t) = insert t (alphabet R) := by
  unfold alphabet
  rw [supp_set h, image_insert, update_self]
  congr 1
  refine image_congr fun j hj => update_of_ne ?_ _ _
  rintro rfl
  exact (mem_supp.mp hj) hi

lemma card_set {R : Tags} {i : Site} {t : F} (hi : R i = 0) (h : t ≠ 0) :
    (supp (update R i t)).card = (supp R).card + 1 := by
  rw [supp_set h, card_insert_of_notMem (by simp [hi])]

def addRate (R : Tags) (t : F) := rate ((supp R).card + 1) (insert t (alphabet R))

lemma shift_set {R : Tags} {i : Site} {t : F} (hi : R i = 0) (h : t ≠ 0) :
    shiftRate (update R i t) = addRate R t := by
  rw [shiftRate, card_set hi h, alpha_set hi h, addRate]

lemma addRate_nn (R : Tags) (t : F) : 0 ≤ addRate R t := rate_nn _ _

lemma alpha_sub {R : Tags} {s : Finset F} :
    alphabet R ⊆ s ↔ ∀ k, R k ≠ 0 → R k ∈ s := by
  simp [alphabet, image_subset_iff]

/-- Change a fixed tag to zero for summation. -/
lemma sum_clear (b : F) (i : Site) (f : Tags → ℝ) :
    ∑ e ∈ ({e | e i = b} : Finset Tags), f (clear e i) =
    ∑ R ∈ ({R | R i = 0} : Finset Tags), f R := by
  refine sum_bij' (fun e _ => clear e i) (fun R _ => update R i b) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · simp
  · simp
  · intro e he; exact restore (mem_filter.mp he).2
  · intro R h
    have r := (mem_filter.mp h).2
    simp [clear, ← r]

lemma sum_pairs {s : Finset Site} (f : Site → Site → ℝ) :
    ∑ z ∈ s.offDiag, f z.1 z.2 = ∑ i ∈ s, ∑ j ∈ s.erase i, f i j := by
  have e : s.offDiag = (s ×ˢ s).filter (fun t => t.2 ≠ t.1) := by
    ext ⟨a, b⟩
    simp [and_assoc, ne_comm]
  rw [e, sum_filter, sum_product]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext j; simp [and_comm]

/-- Average over ordered pairs of distinct witnesses. By concavity, it
suffices to combine the masses of just the two selected witnesses. -/
lemma pair_jensen {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) {s : Finset Site} (h : 1 < s.card)
    (f : Site → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, ∑ j ∈ s.erase i,
      ((s.card / 2 : ℝ) * (f i + f j)) ^ p / ((s.card : ℝ) * (s.card - 1 : ℝ)) ≤
      (∑ i ∈ s, f i)^p := by
  have a : (1 : ℝ) < s.card := by exact_mod_cast h
  have an : (0 : ℝ) < s.card - 1 := sub_pos.mpr a
  let w := 1 / ((s.card : ℝ) * (s.card - 1 : ℝ))
  let g (i j : Site) := (s.card / 2 : ℝ) * (f i + f j)
  have ew : ∑ _z ∈ s.offDiag, w = 1 := by
    rw [sum_pairs (fun _ _ => w)]
    simp only [sum_const, nsmul_eq_mul]
    rw [sum_congr rfl (g := fun _ => ((s.card : ℝ)-1)*w) (by
      intro x hx
      rw [card_erase_of_mem hx, Nat.cast_sub h.le, Nat.cast_one]), sum_const, nsmul_eq_mul]
    unfold w
    field_simp
  have eg : ∑ z ∈ s.offDiag, g z.1 z.2 = s.card * (s.card - 1 : ℝ) * ∑ i ∈ s, f i := by
    rw [sum_pairs]
    simp only [g, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    have z : ∀ i ∈ s, ((s.erase i).card : ℝ) * f i + ∑ j ∈ s.erase i, f j =
        ((s.card : ℝ) - 2) * f i + ∑ j ∈ s, f j := by
      intro i hi
      rw [card_erase_of_mem hi, Nat.cast_sub h.le, Nat.cast_one, sum_erase_eq_sub hi]
      ring
    rw [← sum_add_distrib, sum_congr rfl z, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have e := (Real.concaveOn_rpow hp.le hu).le_map_sum (t := s.offDiag)
    (p := fun z => g z.1 z.2) (w := fun _ => w)
    (fun _ _ => (show 0 ≤ w by unfold w; positivity)) ew
    (fun z _ => mul_nonneg (by positivity) (add_nonneg (hf _) (hf _)))
  simp only [smul_eq_mul, ← mul_sum, eg] at e
  have r : w * ((s.card : ℝ) * (s.card - 1 : ℝ) * ∑ i ∈ s, f i) = ∑ i ∈ s, f i := by
    unfold w
    field_simp
  rw [r, sum_pairs (fun i j => (g i j)^p)] at e
  simpa only [w, g, one_div, div_eq_mul_inv, one_mul, ← mul_sum, mul_comm] using e

end Shannon.Four
