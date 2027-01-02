module

public import F5Four.Ordinary

/-! # Marks on nonzero entries

The distinguished tag is either 3b, 2b or −b. For the first two
possibilities we can often use two shifts, in which case we add
their coverages before taking a power.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset Function Real

def blend (j : F) (n : ℕ) (r s : ℝ) (z : Plane) :=
  r * eta (-j) (many (n+1)) 1 z + s * eta (2*j) (many (n+1)) 2 z

def mix (p : ℝ) (j : F) (n : ℕ) (r s : ℝ) :=
  avg fun z => blend j n r s z ^ p

def own (p : ℝ) (b : F) (i : Site) (R : Tags) :=
  if (supp R).card ≤ 2 ∧ alphabet R ⊆ {-b, 2*b} then
    mix p (scale i*b) (supp R).card (addRate R (-b))
      (if alphabet R ⊆ {-b} then addRate R (2*b) else 0) * spread p R
  else 0

def plus (p : ℝ) (j : F) :=
  avg fun z => (eta j false 3 z + eta (3*j) false 4 z) ^ p

def minus (p : ℝ) (j : F) := avg fun z => eta (3*j) false 5 z ^ p

def extra (p : ℝ) (b : F) (e : Tags) (i : Site) :=
  (if e i = 3*b then own p b i (clear e i) else 0) +
  (if e i = 2*b ∧ clear e i = 0 then plus p (scale i*b) else 0) +
  (if e i = -b ∧ clear e i = 0 then minus p (scale i*b) else 0)

variable {x : X} {p : ℝ} {e R : Tags} {b : F} {i : Site}

private lemma put_mark (x : X) (y : Y) (t a : F) (m : Mode)
    (ht : t ≠ 0) (ha : a ≠ 0) (he : e i = t + a) (hk : b = stamp t a m)
    (ok : ∀ k, (a, m) ∈ options t (clear e i k)) :
    let R := clear e i
    addRate R t * eta (scale i*t) (many ((supp R).card+1)) m (planeAt y i) * density R y ≤
      credit (e, b, y, x) (update R i t) := by
  intro R
  have h0 : R i = 0 := clear_self _ _
  have h : ∀ k, k ≠ i → update R i t k = e k :=
    fun k g => (update_of_ne g _ _).trans (clear_ne g _)
  let A : Marked (e, b, y, x) (update R i t) :=
    ⟨i, a, m, ha, by simp [Block.e, he], fun k g => (h k g).symm, by simp [hk], fun k g => by
      rw [update_self, update_of_ne g]
      exact ok k⟩
  refine le_trans (le_of_eq ?_) A.credit
  rw [shift_set h0 ht, card_set h0 ht, density, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun k => eta (idx (update R i t) k) _ _ _) (mem_univ i),
    rest_off h0, one_mul, mul_assoc]
  congr 2
  · simp [idx, Marked.mode, A]
  · apply prod_congr rfl
    intro k hk
    have ki := (mem_erase.mp hk).1
    simp only [rest, idx, A, Marked.mode, ite_eq_right ki, update_of_ne ki, eta_base, Block.y]

private lemma credits {P Q : Tags} (z : Block) (h : P ≠ Q) :
    credit z P + credit z Q ≤ mass z := by
  have t := sum_le_sum_of_subset_of_nonneg (f := credit z) (subset_univ ({P, Q} : Finset Tags))
    (fun _ _ _ => credit_nn _ _)
  rwa [sum_pair h] at t

private lemma zcredit (x : X) (y : Y) (t a : F) (m : Mode)
    (ht : t ≠ 0) (ha : a ≠ 0) (he : e i = t + a) (hk : b = stamp t a m)
    (ok : (a, m) ∈ options t 0) (h0 : clear e i = 0) :
    eta (scale i*t) false m (planeAt y i) ≤ credit (e, b, y, x) (update (0 : Tags) i t) := by
  have g := put_mark x y t a m ht ha he hk (fun k => by rw [h0]; exact ok)
  have d : density 0 y = 1 := prod_eq_one fun k _ => rest_off rfl _
  simpa [h0, d, addRate, rate, mult, supp, many] using g

private lemma diff {r s : F} (h : r ≠ s) (R : Tags) (i : Site) :
    update R i r ≠ update R i s := fun eq => h (by simpa using congrFun eq i)

private lemma option1 : ∀ w z : F, w ≠ 0 → z = 0 ∨ z ∈ ({-w, 2*w} : Finset F) →
    (-w, (1 : Mode)) ∈ options (-w) z := by
  intro w z hw hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> revert w <;> decide +kernel

private lemma option2 : ∀ w z : F, w ≠ 0 → z = 0 ∨ z ∈ ({-w} : Finset F) →
    (w, (2 : Mode)) ∈ options (2*w) z := by
  intro w z hw hz
  simp only [mem_singleton] at hz
  rcases hz with rfl | rfl <;> revert w <;> decide +kernel

private lemma own_le (hp : 0 < p) (h : b ≠ 0) (hi : e i = 3*b) (x : X) :
    own p b i (clear e i) ≤ value p x b e := by
  unfold own
  split
  · rename_i t
    let R := clear e i
    let u := addRate R (-b)
    let v := if alphabet R ⊆ {-b} then addRate R (2*b) else 0
    let g (z : Plane) := blend (scale i*b) (supp R).card u v z
    change (avg fun z => g z ^ p) * spread p R ≤ _
    rw [← avg_one p (clear_self e i) (t.1.trans (by decide)) (fun z => g z ^ p)]
    apply avg_mono
    intro y
    have a : -b ≠ 2*b := (show ∀ w : F, w ≠ 0 → -w ≠ 2*w by decide) b h
    refine le_trans ?_ (Real.rpow_le_rpow (add_nonneg (credit_nn _ _) (credit_nn _ _))
      (credits _ (diff a R i)) hp.le)
    have vn : 0 ≤ v := by unfold v; split; exact addRate_nn _ _; exact le_rfl
    have gn : 0 ≤ g (planeAt y i) := add_nonneg
      (mul_nonneg (addRate_nn _ _) (eta_nn _ _ _ _)) (mul_nonneg vn (eta_nn _ _ _ _))
    rw [← density_pow, ← Real.mul_rpow gn (density_nn _ _)]
    refine Real.rpow_le_rpow (mul_nonneg gn (density_nn _ _)) ?_ hp.le
    unfold g blend
    rw [add_mul, ← mul_neg, mul_left_comm 2]
    apply add_le_add
    · refine put_mark x y (-b) (-b) 1 (neg_ne_zero.mpr h) (neg_ne_zero.mpr h)
        (hi.trans ((show ∀ w : F, 3*w = -w + -w by decide) _))
        ((show ∀ w : F, w ≠ 0 → w = stamp (-w) (-w) 1 by decide) _ h) ?_
      intro k
      apply option1 b _ h
      exact or_iff_not_imp_left.mpr (alpha_sub.mp t.2 k)
    unfold v
    split
    · rename_i hv
      have n : 2*b ≠ 0 := mul_ne_zero (by decide) h
      refine put_mark x y (2*b) b 2 n h (hi.trans (by ring))
        ((show ∀ w : F, w ≠ 0 → w = stamp (2*w) w 2 by decide) _ h) ?_
      intro k
      apply option2 b _ h
      exact or_iff_not_imp_left.mpr (alpha_sub.mp hv k)
    rw [zero_mul, zero_mul]
    exact credit_nn _ _
  exact value_nn _ _ _ _

private lemma zero_avg (g : Plane → ℝ) (i : Site) :
    avg (fun y => g (planeAt y i)) = avg g := by
  have z := avg_one 0 (R := 0) (i := i) rfl (by simp [supp]) g
  simpa [base, spread, moment, avg_const] using z

private lemma plus_le (hp : 0 < p) (h : b ≠ 0) (hi : e i = 2*b) (r : clear e i = 0) (x : X) :
    plus p (scale i*b) ≤ value p x b e := by
  rw [plus, ← zero_avg _ i]
  apply avg_mono
  intro y
  apply Real.rpow_le_rpow (add_nonneg (eta_nn _ _ _ _) (eta_nn _ _ _ _)) _ hp.le
  rw [mul_left_comm 3]
  refine le_trans (add_le_add ?_ ?_) (credits _ (diff
    ((show ∀ w : F, w ≠ 0 → w ≠ 3*w by decide) b h) 0 i))
  · exact zcredit x y b b 3 h h (hi.trans (by ring))
      ((show ∀ w : F, w ≠ 0 → w = stamp w w 3 by decide) _ h)
      ((show ∀ w : F, w ≠ 0 → (w, 3) ∈ options w 0 by decide) _ h) r
  exact zcredit x y (3*b) (-b) 4 (mul_ne_zero (by decide) h) (neg_ne_zero.mpr h)
    (hi.trans (by ring)) ((show ∀ w : F, w ≠ 0 → w = stamp (3*w) (-w) 4 by decide) _ h)
    ((show ∀ w : F, w ≠ 0 → (-w, 4) ∈ options (3*w) 0 by decide) _ h) r

private lemma minus_le (hp : 0 < p) (h : b ≠ 0) (hi : e i = -b) (r : clear e i = 0) (x : X) :
    minus p (scale i*b) ≤ value p x b e := by
  rw [minus, ← zero_avg _ i]
  apply avg_mono
  intro y
  apply Real.rpow_le_rpow (eta_nn _ _ _ _) _ hp.le
  rw [mul_left_comm 3]
  exact (zcredit x y (3*b) b 5 (mul_ne_zero (by decide) h) h
    (hi.trans ((show ∀ w : F, -w = 3*w + w by decide) b))
    ((show ∀ w : F, w ≠ 0 → w = stamp (3*w) w 5 by decide) _ h)
    ((show ∀ w : F, w ≠ 0 → (w, 5) ∈ options (3*w) 0 by decide) _ h) r).trans
      (single_le_sum (f := credit (e, b, y, x)) (fun _ _ => credit_nn _ _) (mem_univ _))

private lemma colors : ∀ b : F, b ≠ 0 →
    b ≠ 3*b ∧ b ≠ 2*b ∧ b ≠ -b ∧ 3*b ≠ 2*b ∧ 3*b ≠ -b ∧
    2*b ≠ -b ∧ 3*b ≠ 0 ∧ 2*b ≠ 0 ∧ -b ≠ 0 := by decide +kernel

private lemma extra_le (hp : 0 < p) (h : b ≠ 0) (e : Tags) (x : X) (i : Site) :
    extra p b e i ≤ value p x b e := by
  obtain ⟨_, _, _, u, v, w, _⟩ := colors b h
  by_cases c : e i = 3*b
  · simpa only [extra, ite_eq_left c, ite_eq_right (show ¬(e i = 2*b ∧ clear e i = 0) by grind),
      ite_eq_right (show ¬(e i = -b ∧ clear e i = 0) by grind), add_zero] using own_le hp h c x
  by_cases d : e i = 2*b ∧ clear e i = 0
  · unfold extra
    rw [ite_eq_right c, ite_eq_left d, ite_eq_right (by grind), zero_add, add_zero]
    exact plus_le hp h d.1 d.2 x
  unfold extra
  rw [ite_eq_right c, ite_eq_right d, zero_add, zero_add]
  split
  · rename_i g; exact minus_le hp h g.1 g.2 x
  exact value_nn _ _ _ _

private lemma extra_shape (h : b ≠ 0) (g : extra p b e i ≠ 0) :
    e i ≠ 0 ∧ e i ≠ b ∧ ((e i = 3*b ∧ ∀ k, k ≠ i → e k = 0 ∨ e k = -b ∨ e k = 2*b) ∨
      ∀ k, k ≠ i → e k = 0) := by
  obtain ⟨a, c, d, _, _, _, t, u, v⟩ := colors b h
  by_cases w : e i = 3*b ∧ alphabet (clear e i) ⊆ {-b, 2*b}
  · refine ⟨w.1 ▸ t, by grind, .inl ⟨w.1, fun k hk => ?_⟩⟩
    have r := alpha_sub.mp w.2 k
    rw [clear_ne hk] at r
    simp only [mem_insert, mem_singleton] at r
    exact or_iff_not_imp_left.mpr r
  have z : (e i = 2*b ∨ e i = -b) ∧ clear e i = 0 := by
    by_contra n
    have f : own p b i (clear e i) = 0 ∨ e i ≠ 3*b := by unfold own; split <;> grind
    unfold extra at g
    split_ifs at g <;> grind
  refine ⟨by grind, by grind, .inr fun k hk => ?_⟩
  rw [← clear_ne hk e, z.2]
  rfl

theorem site_bound (hp : 0 < p) (hu : p ≤ 1) (h : b ≠ 0) (e : Tags) (x : X) :
    ordinary p b e + ∑ i, extra p b e i ≤ value p x b e := by
  by_cases g : ∀ i, extra p b e i = 0
  · rw [sum_eq_zero (fun i _ => g i), add_zero]
    exact ordinary_le hp hu h e x
  push Not at g
  obtain ⟨i, hi⟩ := g
  obtain ⟨a, c, d, ac, ad, _, _⟩ := colors b h
  obtain ⟨ni, bi, si⟩ := extra_shape h hi
  have z : loc e b = ∅ := by
    ext k
    simp only [mem_loc, notMem_empty, iff_false]
    by_cases ik : k = i
    · exact ik.symm ▸ bi
    rcases si with ⟨_, s⟩|s <;> specialize s k ik <;> grind
  have t (k : Site) (_ : k ∈ univ) (ki : k ≠ i) : extra p b e k = 0 := by
    by_contra bad
    obtain ⟨nk, _, sk⟩ := extra_shape h bad
    rcases si with ⟨_, s⟩|s <;> specialize s k ki
    · rcases sk with ⟨q, _⟩|q
      · grind
      exact ni (q i ki.symm)
    exact nk s
  simp only [ordinary, z, sum_empty, zero_add, sum_eq_single_of_mem i (mem_univ i) t]
  exact extra_le hp h e x i

end Shannon.Four
