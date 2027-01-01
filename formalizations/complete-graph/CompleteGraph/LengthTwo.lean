module

public import CompleteGraph.Extremal

/-!
# Two-coordinate words

Regard a word as a marked cell of a square grid. Every row and column
has at most two marks. Among five marks some row has a single mark.
Outside its column the remaining marks must then agree pairwise in a
coordinate, forcing three in a line.
-/

public section
namespace Shannon.Complete
open Finset

namespace Grid
variable {n : ℕ} {A : Finset (Fin 2 → Fin n)}

private lemma different {x y : Fin 2 → Fin n} (h : x ≠ y) :
    x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
  by_contra! e
  exact h (funext fun i => by fin_cases i; exact e.1; exact e.2)

/-- A row or column cannot contain three cells. -/
private lemma degree (h : Independent A) (i : Fin 2) (t : Fin n) :
    (A.filter fun x => x i = t).card ≤ 2 := by
  by_contra! h'
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp h'
  simp only [mem_filter] at hx hy hz
  obtain ⟨j, hj⟩ := h x hx.1 y hy.1 z hz.1 xy yz xz.symm
  have := different xy
  have := different xz
  have := different yz
  fin_cases i <;> fin_cases j <;> grind [ExactlyTwo]

/-- An odd number of cells forces a row of size one. -/
private lemma singleton_row (h : Independent A) (hc : A.card = 5) :
    ∃ x ∈ A, ∀ y ∈ A, y 0 = x 0 → y = x := by
  have one : ∃ t, (A.filter fun x => x 0 = t).card = 1 := by
    by_contra! h'
    have eq : A.card = ∑ _t ∈ A.image (· 0), 2 := by
      rw [card_eq_sum_card_image (· 0) A]
      apply sum_congr rfl
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      have : 0 < (A.filter fun y => y 0 = x 0).card :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      have := degree h 0 (x 0)
      have := h' (x 0)
      omega
    rw [sum_const, smul_eq_mul] at eq
    omega
  obtain ⟨t, ht⟩ := one
  obtain ⟨x, hx, hu⟩ := card_eq_one_iff_existsUnique.mp ht
  simp only [mem_filter] at hx hu
  exact ⟨x, hx.1, fun y hy e => hu y ⟨hy, e.trans hx.2⟩⟩

theorem card_le (h : Independent A) : A.card ≤ 4 := by
  by_contra! h'
  obtain ⟨B, sub, hc⟩ := exists_subset_card_eq (show 5 ≤ A.card from h')
  have hb : Independent B := fun x hx y hy z hz => h x (sub hx) y (sub hy) z (sub hz)
  obtain ⟨p, hp, uniq⟩ := singleton_row hb hc
  let T := B.filter fun x => ¬ x 1 = p 1
  have ht : 2 < T.card := by
    have e := card_filter_add_card_filter_not (s := B) fun x => x 1 = p 1
    have := degree hb 1 (p 1)
    unfold T
    omega
  have pair {x y} (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      x 0 = y 0 ∨ x 1 = y 1 := by
    simp only [T, mem_filter] at hx hy
    have xp : x ≠ p := fun e => hx.2 (congrFun e 1)
    have yp : y ≠ p := fun e => hy.2 (congrFun e 1)
    have := mt (uniq x hx.1) xp
    have := mt (uniq y hy.1) yp
    obtain ⟨j, hj⟩ := hb x hx.1 y hy.1 p hp xy yp xp.symm
    fin_cases j <;> grind [ExactlyTwo]
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp ht
  have := pair hx hy xy
  have := pair hx hz xz
  have := pair hy hz yz
  have := different xy
  have := different xz
  have := different yz
  obtain ⟨i, hi⟩ := hb x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z
    (mem_filter.mp hz).1 xy yz xz.symm
  fin_cases i <;> grind [ExactlyTwo]

end Grid

/-- Four cells of a binary square are optimal over every larger alphabet. -/
theorem alpha_two {n : ℕ} (hn : 2 ≤ n) : alpha n 2 = 4 := by
  obtain ⟨A, hA, e⟩ := (alpha_greatest n 2).1
  exact le_antisymm (e.symm.trans_le (Grid.card_le hA)) (binary_le_alpha hn 2)

end Shannon.Complete
