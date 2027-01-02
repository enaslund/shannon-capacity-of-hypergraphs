module

public import F5Four.Sites

/-! # A mark on a zero entry of the shift -/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset Function Real

def value (p : ℝ) (x : X) (b : F) (e : Tags) :=
  avg fun y : Y => mass (e, b, y, x) ^ p

lemma value_nn (p : ℝ) (x : X) (b : F) (e : Tags) : 0 ≤ value p x b e :=
  avg_nn fun _ => rpow_nonneg (mass_nn _) _

def density (R : Tags) (y : Y) := ∏ k, rest R k (planeAt y k)

lemma density_nn (R : Tags) (y : Y) : 0 ≤ density R y :=
  prod_nonneg fun _ _ => rest_nn _ _ _

lemma density_pow (R : Tags) (y : Y) (p : ℝ) :
    density R y ^ p = base p R (planeAt y) :=
  (Real.finsetProd_rpow _ _ (fun _ _ => rest_nn _ _ _) _).symm

lemma density_set {R : Tags} {i : Site} (h : R i = 0) (t : F) (y : Y) :
    density (update R i t) y = eta (scale i * t) false 0 (planeAt y i) * density R y := by
  rw [density, density, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase univ (fun k => rest R k (planeAt y k)) (mem_univ i), rest_off h, one_mul]
  congr 1
  · rw [rest, idx, update_self]
  exact prod_congr rfl fun k hk => by
    rw [rest, rest, idx, idx, update_of_ne (mem_erase.mp hk).1]

/-- Contribution from a mark when its tag occurs exactly once. -/
def solo (p : ℝ) (b : F) (R : Tags) :=
  if (supp R).card ≤ 3 ∧ b ∉ alphabet R then shiftRate R ^ p * spread p R else 0

def pairMoment (p : ℝ) (u v : F) :=
  avg fun y => avg fun z => (eta u false 0 y + eta v false 0 z) ^ p

def pairFactor (p : ℝ) (n : ℕ) (r : ℝ) :=
  (((n : ℝ)/2) * r) ^ p / ((n : ℝ) * ((n : ℝ)-1))

/-- Contribution per ordered pair when there are at least two occurrences. -/
def twin (p : ℝ) (b : F) (i j : Site) (R : Tags) :=
  if (supp R).card ≤ 2 then
    pairFactor p ((loc R b).card+2) (addRate R b) *
      pairMoment p (scale i * b) (scale j * b) * spread p R
  else 0

def ordinary (p : ℝ) (b : F) (e : Tags) :=
  (∑ i ∈ loc e b, solo p b (clear e i)) +
  ∑ i ∈ loc e b, ∑ j ∈ (loc e b).erase i, twin p b i j (clear (clear e i) j)

private def part (e : Tags) (i : Site) (y : Y) :=
  shiftRate (clear e i) * density (clear e i) y

private lemma part_nn (e : Tags) (i : Site) (y : Y) : 0 ≤ part e i y :=
  mul_nonneg (shiftRate_nn _) (density_nn _ _)

variable {x : X} {p : ℝ} {e : Tags} {b : F} {i j : Site}

private lemma part_credit (h : b ≠ 0) (hi : i ∈ loc e b) (x : X) (y : Y) :
    part e i y ≤ credit (e, b, y, x) (clear e i) := by
  let A : Marked (e, b, y, x) (clear e i) :=
    ⟨i, b, 0, h, by simpa [Block.e] using mem_loc.mp hi,
      fun k hk => (clear_ne hk _).symm, by
        rw [clear_self]; exact (show ∀ u : F, u = stamp 0 u 0 by decide) b,
      fun k _ => by rw [clear_self]; exact
        (show ∀ u v : F, u ≠ 0 → (u, (0 : Mode)) ∈ options 0 v by decide +kernel) b _ h⟩
  have t : ∀ k, A.mode k = 0 := by intro k; simp [A, Marked.mode]
  simpa only [t, eta_base, part, density, rest, Block.y] using A.credit

private lemma parts_le (h : b ≠ 0) (x : X) (y : Y) (e : Tags) :
    ∑ i ∈ loc e b, part e i y ≤ mass (e, b, y, x) := by
  have inj : Set.InjOn (clear e) (loc e b) := by
    intro a ha c _ q
    by_contra ac
    have t := congrFun q a
    rw [clear_self, clear_ne ac, mem_loc.mp ha] at t
    exact h t.symm
  refine (sum_le_sum fun i hi => part_credit h hi x y).trans ?_
  have q := sum_le_sum_of_subset_of_nonneg (f := credit (e, b, y, x))
    (subset_univ ((loc e b).image (clear e))) (fun _ _ _ => credit_nn _ _)
  rwa [sum_image inj] at q

private lemma solo_part (p : ℝ) (b : F) (e : Tags) (i : Site) :
    solo p b (clear e i) ≤ avg fun y => part e i y ^ p := by
  rw [solo]
  split
  · rename_i t
    simp only [part, Real.mul_rpow (shiftRate_nn _) (density_nn _ _), density_pow]
    have z := avg_one p (clear_self e i) t.1 (fun _ => (shiftRate (clear e i))^p)
    rw [avg_const] at z
    exact le_of_eq z.symm
  exact avg_nn fun _ => rpow_nonneg (part_nn _ _ _) _

lemma loc_twice (h : b ≠ 0) (hi : i ∈ loc e b) (hj : j ∈ (loc e b).erase i) :
    (loc (clear (clear e i) j) b).card + 2 = (loc e b).card := by
  have c := card_pos.mpr (show ((loc e b).erase i).Nonempty from ⟨j, hj⟩)
  rw [clear_loc h, clear_loc h, card_erase_of_mem hj, card_erase_of_mem hi]
  rw [card_erase_of_mem hi] at c
  omega

private lemma twin_part (p : ℝ) (h : b ≠ 0) (hi : i ∈ loc e b) (hj : j ∈ (loc e b).erase i) :
    let n : ℝ := (loc e b).card
    twin p b i j (clear (clear e i) j) ≤
      avg fun y => ((n/2)*(part e i y + part e j y))^p / (n*(n-1)) := by
  intro n
  let R := clear (clear e i) j
  have ji := (mem_erase.mp hj).1
  have ri : R i = 0 := (clear_ne ji.symm _).trans (clear_self _ _)
  have rj : R j = 0 := clear_self _ _
  have left : update R j b = clear e i :=
    restore ((clear_ne ji e).trans (mem_loc.mp (mem_erase.mp hj).2))
  have right : update R i b = clear e j := by
    rw [show R = clear (clear e j) i by unfold R clear; rw [update_comm ji]]
    exact restore ((clear_ne ji.symm e).trans (mem_loc.mp hi))
  unfold twin
  split
  · rename_i small
    rw [loc_twice h hi hj]
    let g (z w : Plane) := (eta (scale i*b) false 0 z + eta (scale j*b) false 0 w) ^ p
    have q := avg_two p ri rj ji.symm (le_trans small (by decide)) g
    rw [mul_assoc]
    change pairFactor p _ _ * ((avg fun z => avg (g z)) * spread p R) ≤ _
    rw [← q]
    rw [← avg_mul]
    exact le_of_eq (congrArg avg (funext fun y => by
      have t : part e i y + part e j y =
          addRate R b * ((eta (scale i*b) false 0 (planeAt y i) +
            eta (scale j*b) false 0 (planeAt y j)) * density R y) := by
        unfold part
        rw [← left, ← right, shift_set ri h, shift_set rj h, density_set ri, density_set rj]
        ring
      rw [t, ← mul_assoc (n/2), Real.mul_rpow (mul_nonneg (by positivity) (addRate_nn _ _))
        (mul_nonneg (add_nonneg (eta_nn _ _ _ _) (eta_nn _ _ _ _)) (density_nn _ _)),
        Real.mul_rpow (add_nonneg (eta_nn _ _ _ _) (eta_nn _ _ _ _)) (density_nn _ _),
        density_pow]
      unfold g pairFactor n R
      ring))
  have s : (1 : ℝ) < n := by
    unfold n
    exact_mod_cast (show 1 < (loc e b).card by have := loc_twice h hi hj; omega)
  exact avg_nn fun y => div_nonneg (rpow_nonneg
    (mul_nonneg (by positivity) (add_nonneg (part_nn _ _ _) (part_nn _ _ _))) _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr s.le))

theorem ordinary_le (hp : 0 < p) (hu : p ≤ 1) (h : b ≠ 0) (e : Tags) (x : X) :
    ordinary p b e ≤ value p x b e := by
  unfold ordinary value
  by_cases c : 1 < (loc e b).card
  · have z (i : Site) (hi : i ∈ loc e b) : solo p b (clear e i) = 0 := by
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((loc e b).erase i).card by
        rw [card_erase_of_mem hi]; omega)
      have r : b ∈ alphabet (clear e i) := mem_alpha.mpr
        ⟨h, j, (clear_ne (mem_erase.mp hj).1 _).trans (mem_loc.mp (mem_erase.mp hj).2)⟩
      simp [solo, r]
    rw [sum_eq_zero z, zero_add]
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => twin_part p h hi hj).trans ?_
    simp only [← avg_sum]
    apply avg_mono
    intro y
    exact (pair_jensen hp hu c (fun i => part e i y) (fun i => part_nn _ _ _)).trans
      (rpow_le_rpow (sum_nonneg fun _ _ => part_nn _ _ _) (parts_le h x y e) hp.le)
  have z (i : Site) (hi : i ∈ loc e b) : (loc e b).erase i = ∅ :=
    card_eq_zero.mp (by rw [card_erase_of_mem hi]; omega)
  rw [sum_eq_zero (s := loc e b) (f := fun i => ∑ j ∈ (loc e b).erase i,
    twin p b i j (clear (clear e i) j)) (fun i hi => by rw [z i hi, sum_empty]), add_zero]
  rcases (loc e b).eq_empty_or_nonempty with t|⟨i, hi⟩
  · rw [t, sum_empty]
    exact value_nn p x b e
  rw [← add_sum_erase _ _ hi, z i hi, sum_empty, add_zero]
  exact (solo_part p b e i).trans (avg_mono fun y =>
    Real.rpow_le_rpow (part_nn _ _ _)
      ((single_le_sum (f := fun i => part e i y) (fun _ _ => part_nn _ _ _) hi).trans
       (parts_le h x y e)) hp.le)

end Shannon.Four
