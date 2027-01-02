module

public import F5Four.Score

/-!
# Summing over sparse shifts

A partial assignment needs only three statistics. We keep its size,
its set of nonzero values and the multiplicity of one designated value.
Fixing one further nonzero entry reduces the remaining size budget by one.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset Function

structure Shape where
  n : ℕ
  vals : Finset F
  copies : ℕ

def shape (b : F) (R : Tags) : Shape :=
  ⟨(supp R).card, alphabet R, (loc R b).card⟩

def Shape.start : Shape := ⟨0, ∅, 0⟩

def Shape.put (b t : F) (r : Shape) : Shape :=
  ⟨r.n+1, insert t r.vals, r.copies + if t = b then 1 else 0⟩

def Shape.price (r : Shape) := rate r.n r.vals
def Shape.more (r : Shape) (t : F) := rate (r.n+1) (insert t r.vals)

def nz : Finset F := univ.erase 0

variable {s : Finset Site} {b t : F} {i : Site} {R : Tags}

lemma shape_zero (hb : b ≠ 0) : shape b 0 = Shape.start := by
  simp [shape, Shape.start, alphabet, supp, loc, Ne.symm hb]

lemma shape_update (hb : b ≠ 0) (hi : R i = 0) (ht : t ≠ 0) :
    shape b (update R i t) = Shape.put b t (shape b R) := by
  have h : loc (update R i t) b = if t = b then insert i (loc R b) else loc R b := by
    ext k
    by_cases e : k = i
    · subst k
      split <;> simp_all [Ne.symm hb]
    split <;> simp [e, update_of_ne]
  simp only [shape, Shape.put, card_set hi ht, alpha_set hi ht, h]
  split
  · rw [card_insert_of_notMem (by simp [hi, Ne.symm hb])]
  rw [add_zero]

def freeSites (s : Finset Site) (n : ℕ) : Finset Tags :=
  {R | supp R ⊆ s ∧ (supp R).card ≤ n}

@[simp] lemma mem_free {n : ℕ} :
    R ∈ freeSites s n ↔ supp R ⊆ s ∧ (supp R).card ≤ n := by simp [freeSites]

lemma free_zero (s : Finset Site) : freeSites s 0 = {0} := by
  ext R
  simp only [mem_free, mem_singleton]
  constructor
  · intro h
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2)
    funext i
    exact not_ne_iff.mp fun g => (notMem_empty i) (e ▸ mem_supp.mpr g : i ∈ (∅ : Finset Site))
  rintro rfl
  simp [supp]

lemma free_empty (n : ℕ) : freeSites ∅ n = {0} := by
  rw [← free_zero ∅]
  ext R
  simp [show supp R ⊆ ∅ ↔ supp R = ∅ by simp]
  grind

lemma free_avoid (s : Finset Site) (n : ℕ) :
    freeSites (univ \ s) n = (avoid s).filter fun R => (supp R).card ≤ n := by
  ext R
  simp [avoid, subset_iff]
  grind

def layer (w : F → ℝ) (b : F) (g : Shape → ℝ) (s : Finset Site) (n : ℕ) : ℝ :=
  ∑ R ∈ freeSites s n, g (shape b R) * ∏ i, w (idx R i)

variable {w : F → ℝ}

lemma layer_end (hw : w 0 = 1) (hb : b ≠ 0) (g : Shape → ℝ) (s : Finset Site) (n : ℕ)
    (h : s = ∅ ∨ n = 0) : layer w b g s n = g Shape.start := by
  have r : freeSites s n = {0} := by
    rcases h with rfl|rfl
    · exact free_empty _
    · exact free_zero _
  simp [layer, r, shape_zero hb, idx, hw]

private lemma prod_set (hw : w 0 = 1) (hi : R i = 0) (t : F) :
    ∏ k, w (idx (update R i t) k) = w (scale i*t) * ∏ k, w (idx R k) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun k => w (idx R k)) (mem_univ i)]
  simp only [idx, update_self, hi, mul_zero, hw, one_mul]
  congr 1
  exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]

private lemma absent {n : ℕ} (h : i ∉ s) (e : R ∈ freeSites s n) : R i = 0 :=
  not_ne_iff.mp fun f => h ((mem_free.mp e).1 (mem_supp.mpr f))

private lemma fiber (n : ℕ) (h : i ∉ s) (ht : t ≠ 0) :
    (freeSites (insert i s) (n+1)).filter (fun R => R i = t) =
    (freeSites s n).image (fun R => update R i t) := by
  ext R
  constructor
  · rintro v
    obtain ⟨m, g⟩ := mem_filter.mp v
    obtain ⟨a, c⟩ := mem_free.mp m
    have e : supp R = insert i (supp (clear R i)) := by
      rw [← supp_set ht, restore g]
    rw [e] at a c
    have q : i ∉ supp (clear R i) := by simp
    rw [card_insert_of_notMem q] at c
    refine mem_image.mpr ⟨clear R i, mem_free.mpr ⟨?_, by omega⟩, restore g⟩
    intro k hk
    exact (mem_insert.mp (a (mem_insert_of_mem hk))).resolve_left (by grind)
  intro v
  obtain ⟨S, m, rfl⟩ := mem_image.mp v
  have u := absent h m
  obtain ⟨a, c⟩ := mem_free.mp m
  exact mem_filter.mpr ⟨mem_free.mpr ⟨by rw [supp_set ht]; exact insert_subset_insert _ a,
    by rw [card_set u ht]; omega⟩, update_self _ _ _⟩

private lemma fiber_zero (n : ℕ) (h : i ∉ s) :
    (freeSites (insert i s) n).filter (fun R => R i = 0) = freeSites s n := by
  ext R
  rw [mem_filter]
  constructor
  · rintro ⟨g, u⟩
    obtain ⟨a, c⟩ := mem_free.mp g
    refine mem_free.mpr ⟨fun k hk => (mem_insert.mp (a hk)).resolve_left ?_, c⟩
    rintro rfl
    exact (mem_supp.mp hk) u
  intro v
  obtain ⟨a, c⟩ := mem_free.mp v
  exact ⟨mem_free.mpr ⟨a.trans (subset_insert _ _), c⟩, absent h v⟩

theorem layer_step (hw : w 0 = 1) (hb : b ≠ 0) (g : Shape → ℝ) (h : i ∉ s) (n : ℕ) :
    layer w b g (insert i s) (n+1) = layer w b g s (n+1) +
    ∑ t ∈ nz, w (scale i*t) * layer w b (fun r => g (Shape.put b t r)) s n := by
  unfold layer
  rw [← sum_fiberwise _ (fun R => R i), ← add_sum_erase _ _ (mem_univ (0 : F)), fiber_zero _ h]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have nt := (mem_erase.mp ht).1
  rw [fiber _ h nt, sum_image, mul_sum]
  · refine sum_congr rfl fun R hR => ?_
    rw [shape_update hb (absent h hR) nt, prod_set hw (absent h hR), mul_left_comm]
  intro R hr S hs e
  funext k
  by_cases a : k = i
  · subst k
    exact (absent h hr).trans (absent h hs).symm
  simpa [update_of_ne a] using congrFun e k

def soloEnd (p : ℝ) (b : F) (r : Shape) :=
  if b ∈ r.vals then 0 else r.price^p

def pairEnd (p : ℝ) (b : F) (r : Shape) :=
  pairFactor p (r.copies + 2) (r.more b)

def ownEnd (p : ℝ) (b j : F) (r : Shape) :=
  if r.vals ⊆ {-b, 2*b} then
    mix p j r.n (r.more (-b)) (if r.vals ⊆ {-b} then r.more (2*b) else 0)
  else 0

theorem as_total : total = layer rho 1 Shape.price univ 3 := by
  have f : freeSites univ 3 = univ.filter (fun R => (supp R).card ≤ 3) := by ext; simp
  rw [layer, f]
  refine (sum_subset (subset_univ _) (f := weight) ?_).symm
  intro R _ h
  simp only [mem_filter, mem_univ, true_and] at h
  have e : mult (supp R).card (alphabet R) = 0 := by unfold mult; split <;> omega
  simp [weight, shiftRate, rate, e]

lemma solo_sum (p : ℝ) (b : F) (i : Site) :
    ∑ R ∈ avoid {i}, solo p b R =
    layer (moment p) b (soloEnd p b) (univ \ {i}) 3 := by
  rw [layer, free_avoid, sum_filter]
  refine sum_congr rfl fun R _ => ?_
  simp only [solo, soloEnd, shape, Shape.price, shiftRate, spread]
  split_ifs <;> simp_all

lemma twin_sum (p : ℝ) (b : F) (i j : Site) :
    ∑ R ∈ avoid {i, j}, twin p b i j R =
    pairMoment p (scale i*b) (scale j*b) *
      layer (moment p) b (pairEnd p b) (univ \ {i, j}) 2 := by
  rw [layer, free_avoid, sum_filter, mul_sum]
  refine sum_congr rfl fun R _ => ?_
  simp only [twin, pairEnd, shape, Shape.more, addRate, spread]
  split <;> ring

lemma own_sum (p : ℝ) (b : F) (i : Site) :
    ∑ R ∈ avoid {i}, own p b i R =
    layer (moment p) b (ownEnd p b (scale i*b)) (univ \ {i}) 2 := by
  rw [layer, free_avoid, sum_filter]
  refine sum_congr rfl fun R _ => ?_
  simp only [own, ownEnd, shape, Shape.more, addRate, spread]
  by_cases h : (supp R).card ≤ 2
  · by_cases u : alphabet R ⊆ {-b, 2*b} <;>
      simp only [h, u, true_and, ite_true, ite_false, zero_mul]
    rfl
  simp only [h, false_and, ite_false]

lemma moment_zero (p : ℝ) : moment p 0 = 1 := by
  simp [moment, eta_zero, Real.one_rpow, avg_const]

end Shannon.Four
