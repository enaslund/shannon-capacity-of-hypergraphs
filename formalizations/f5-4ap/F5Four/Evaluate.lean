module

public import F5Four.Moments

/-!
# Evaluating sparse layers

The recursion branches on zero and the four nonzero field elements.
Stopping at depth n leaves an expression of uniform degree n+1, so
the entire sum is computed with natural-number additions and products.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four.Cert
open Finset

def sites : List Site := [0, 1, 2, 3, 4, 5, 6, 7]

lemma sites_set : sites.toFinset = univ := by ext i; fin_cases i <;> decide

lemma unit_sum {f : F → ℝ} {g : F → Box} {k : ℕ} (h : ∀ b, b ≠ 0 → Encl k (f b) (g b)) :
    Encl k (∑ b ∈ nz, f b) (accum units g) := by
  have e : units.toFinset = nz := by decide +kernel
  rw [← e]
  exact Encl.sum _ (by decide) _ _ fun i hi => h i (mem_erase.mp
    (e ▸ List.mem_toFinset.mpr hi : i ∈ nz)).1

lemma site_sum {f : Site → ℝ} {g : Site → Box} {k : ℕ} (h : ∀ i, Encl k (f i) (g i)) :
    Encl k (∑ i, f i) (accum sites g) := by
  rw [← sites_set]
  exact Encl.sum _ (by decide) _ _ fun i _ => h i

def walk (w : F → Box) (b : F) : List Site → ℕ → (Shape → Box) → Box
  | [], n, g => lift n (g Shape.start)
  | _::_, 0, g => g Shape.start
  | i::l, n+1, g =>
    add (walk w b l (n+1) g)
      (accum units fun t => mul (w (scale i*t)) (walk w b l n (fun r => g (Shape.put b t r))))

theorem walk_spec {w : F → ℝ} {v : F → Box} {b : F}
    (hw : w 0 = 1) (hv : ∀ z, Encl 1 (w z) (v z)) (hb : b ≠ 0)
    (l : List Site) (hl : l.Nodup) (n : ℕ) {f : Shape → ℝ} {g : Shape → Box}
    (hg : ∀ r, Encl 1 (f r) (g r)) :
    Encl (n+1) (layer w b f l.toFinset n) (walk v b l n g) := by
  induction l generalizing n f g with
  | nil =>
    rw [walk, List.toFinset_nil, layer_end hw hb _ _ _ (.inl rfl), Nat.add_comm]
    exact (hg _).up _
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    cases n with
    | zero =>
      rw [walk, layer_end hw hb _ _ _ (.inr rfl)]
      exact hg _
    | succ n =>
      rw [walk, List.toFinset_cons, layer_step hw hb _ (by simpa using hl.1)]
      refine (ih hl.2 _ hg).plus (unit_sum (fun t _ => ?_))
      rw [Nat.add_comm (n+1)]
      exact (hv _).times
        (ih hl.2 n (fun r => hg (Shape.put b t r)))

def numerator (j : F) : Box := exactNat (rhoN j)
def percent (t : ℕ) : Box := exactNat (t * (denom/100))
def normSum := walk numerator 1 sites 3 (fun r => percent (mult r.n r.vals))

lemma norm_spec : Encl 4 total normSum := by
  have t : ∀ z, Encl 1 (rho z) (numerator z) := by
    intro z
    simp only [Encl, numerator, exactNat, rho, pow_one, div_mul_cancel₀ _ denom_pos.ne', le_refl,
      and_self]
  rw [as_total, ← sites_set]
  apply walk_spec rho_zero t (by decide) _ (by decide)
  intro r
  simp only [Encl, Shape.price, rate, percent, exactNat, pow_one]
  norm_num [denom]
  constructor <;> linarith

def soloBox (q : Node) (b : F) (r : Shape) :=
  if b ∈ r.vals then exactNat 0 else power q (mult r.n r.vals) 100

def pairBox (q : Node) (b : F) (r : Shape) :=
  let n := r.copies + 2
  divide (power q (n * mult (r.n+1) (insert b r.vals)) 200) (n * (r.copies+1))

def ownBox (q : Node) (b j : F) (r : Shape) :=
  if r.vals ⊆ {-b, 2*b} then
    mixed q j (many (r.n+1)) (mult (r.n+1) (insert (-b) r.vals))
      (if r.vals ⊆ {-b} then mult (r.n+1) (insert (2*b) r.vals) else 0)
  else exactNat 0

lemma solo_spec (q : Node) (b : F) (r : Shape) :
    Encl 1 (soloEnd q.p b r) (soloBox q b r) := by
  unfold soloBox soloEnd
  split
  · exact Encl.zero _
  simpa [Shape.price, rate] using power_encl q (mult r.n r.vals) 100 (by decide)

lemma pair_spec (q : Node) (b : F) (r : Shape) :
    Encl 1 (pairEnd q.p b r) (pairBox q b r) := by
  let n := r.copies + 2
  let m := mult (r.n+1) (insert b r.vals)
  have h := (power_encl q (n*m) 200 (by decide)).div
    (show 0 < n * (r.copies+1) by unfold n; positivity)
  convert h using 2
  unfold pairEnd pairFactor Shape.more rate n m
  push_cast
  congr 1 <;> ring_nf
  rfl

lemma own_spec (q : Node) (b j : F) (r : Shape) :
    Encl 1 (ownEnd q.p b j r) (ownBox q b j r) := by
  simp only [ownBox, ownEnd]
  by_cases h : r.vals ⊆ {-b, 2*b}
  · simp only [h, ite_true]
    convert mixed_spec q j r.n (mult (r.n+1) (insert (-b) r.vals))
      (if r.vals ⊆ {-b} then mult (r.n+1) (insert (2*b) r.vals) else 0) using 2
    rw [Shape.more, rate]
    split <;> simp [Shape.more, rate]
  simp only [h, ite_false]
  exact Encl.zero _

/-! ## From sparse layers to bounds on the whole score -/

set_option maxHeartbeats 2000000 in
private lemma norm_check : normSum.hi * 1000000 ≤ 1231001 * denom ^ 4 := by decide +kernel

theorem budget_ok : total ≤ budget := by
  have r : (normSum.hi : ℝ) * 1000000 ≤ 1231001 * (denom : ℝ)^4 := by
    exact_mod_cast norm_check
  apply le_of_mul_le_mul_right _ (pow_pos denom_pos 4)
  unfold budget
  linarith only [norm_spec.2, r]

def skip (i : Site) := sites.filter fun k => k != i

lemma skip_nd (i : Site) : (skip i).Nodup :=
  List.Nodup.filter _ (by decide : sites.Nodup)

lemma skip_set (i : Site) : (skip i).toFinset = univ.erase i := by
  rw [skip, List.toFinset_filter, sites_set]
  ext; simp

def skipTwo (i j : Site) := (skip i).filter fun k => k != j

lemma skipTwo_set (i j : Site) : (skipTwo i j).toFinset = univ \ {i, j} := by
  rw [skipTwo, List.toFinset_filter, skip_set]
  ext k
  simp

variable (q : Node)

def cell (b : F) (i : Site) : Box :=
  add (add (walk (single q) b (skip i) 3 (soloBox q b))
    (accum (skip i) fun j =>
      mul (joint q (scale i*b) (scale j*b)) (walk (single q) b (skipTwo i j) 2 (pairBox q b))))
    (add (lift 1 (walk (single q) b (skip i) 2 (ownBox q b (scale i*b))))
      (lift 3 (add (posTerm q (scale i*b)) (negTerm q (scale i*b)))))

def evaluate : Box :=
  mul (power q 4000000 1231001) (accum units fun b => accum sites (cell q b))

lemma cell_spec (b : F) (h : b ≠ 0) (i : Site) :
    Encl 4 (branch q.p b i) (cell q b i) := by
  have w := moment_zero q.p
  simp only [branch, cell, solo_sum, twin_sum, own_sum, sdiff_singleton_eq_erase]
  rw [add_assoc _ (plus _ _), ← skip_set]
  apply Encl.plus
  · apply Encl.plus
    · exact walk_spec w (single_spec q) h _ (skip_nd _) 3 (solo_spec _ _)
    apply Encl.sum _ (skip_nd _)
    intro j _
    rw [← skipTwo_set]
    exact (joint_spec q _ _).times
      (walk_spec w (single_spec q) h _ ((skip_nd _).filter _) 2 (pair_spec _ _))
  apply Encl.plus
  · exact (walk_spec w (single_spec q) h _ (skip_nd _) 2 (own_spec q _ _)).up 1
  exact ((pos_spec q _).plus (neg_spec q _)).up 3

theorem evaluate_spec : Encl 5 (score q.p) (evaluate q) := by
  have h : Encl 1 ((4/budget)^q.p) (power q 4000000 1231001) := by
    rw [show (4/budget) = ((4000000 : ℕ) : ℝ) / ((1231001 : ℕ) : ℝ) by norm_num [budget]]
    exact power_encl _ _ _ (by decide)
  exact h.times (unit_sum fun b hb => site_sum (cell_spec q b hb))

end Shannon.Four.Cert
