module

public import Shannon.Growth
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Ordered quotients with directed ternary relations

For a weak triple the middle label has a later rank than some endpoint,
unless all three labels agree. The test includes triples with repeated
labels. No symmetry of the relation is assumed.

Group outer words by a single integer sum. Each fiber is a code, and
the number of fibers grows at most linearly in the length.
-/

namespace Shannon
open Finset

/-- Ranks need not distinguish labels that are never compared. -/
def DirectedOrder {α : Type} (H : Weak α) (r : α → ℕ) : Prop :=
  ∀ i j k, H i j k → r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)

namespace DirectedOrder

variable {α : Type} [Fintype α] {H : Weak α} {r : α → ℕ}

/-- The earlier endpoint alone has more than twice the middle score. -/
def score (r : α → ℕ) (i : α) : ℕ := 3 ^ ((∑ j, r j) - r i)

lemma earlier {i j : α} (h : r i < r j) : 2 * score r j < score r i := by
  have hj : r j ≤ ∑ k, r k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hle : (∑ k, r k) - r j + 1 ≤ (∑ k, r k) - r i := by omega
  have hs := Nat.pow_le_pow_right (by decide : 0 < 3) hle
  rw [pow_succ] at hs
  unfold score
  have : 0 < 3 ^ ((∑ k, r k) - r j) := Nat.pow_pos (by decide)
  omega

/-- Word length times the sum of all scores bounds the integer sum. -/
def level (r : α → ℕ) {n : ℕ} (w : Fin n → α) :
    Fin (n * (∑ i, score r i) + 1) :=
  ⟨∑ j, score r (w j), Nat.lt_succ_of_le (by
    have h := sum_le_card_nsmul (univ : Finset (Fin n)) (fun j => score r (w j))
      (∑ i, score r i) (fun j _ => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (w j)))
    simpa using h)⟩

theorem level_eq (ord : DirectedOrder H r) {n : ℕ} {x y z : Fin n → α}
    (h : ∀ i, H (x i) (y i) (z i)) (hx : level r x ≤ level r y)
    (hz : level r z ≤ level r y) : x = y ∧ y = z := by
  have step (j : Fin n) :
      2 * score r (y j) < score r (x j) + score r (z j) ∨
        (x j = y j ∧ y j = z j) := by
    rcases ord _ _ _ (h j) with hh | hh | hh
    · exact .inl (lt_of_lt_of_le (earlier hh) (Nat.le_add_right _ _))
    · exact .inl (lt_of_lt_of_le (earlier hh) (Nat.le_add_left _ _))
    · exact .inr hh
  have le (j : Fin n) (_ : j ∈ univ) :
      2 * score r (y j) ≤ score r (x j) + score r (z j) := by
    rcases step j with hlt | ⟨h₁,h₂⟩
    · exact hlt.le
    · rw [h₁,← h₂,two_mul]
  have eq : (∑ j, 2 * score r (y j)) = ∑ j, (score r (x j) + score r (z j)) := by
    apply le_antisymm (sum_le_sum le)
    rw [← mul_sum, sum_add_distrib, two_mul]
    exact add_le_add (Fin.le_def.mp hx) (Fin.le_def.mp hz)
  have each (j : Fin n) := (step j).resolve_left
    (not_lt_of_ge ((sum_eq_sum_iff_of_le le).mp eq j (mem_univ _)).ge)
  exact ⟨funext fun j => (each j).1, funext fun j => (each j).2⟩

theorem fiber_isCode (ord : DirectedOrder H r) {n : ℕ}
    (a : Fin (n * (∑ i, score r i) + 1)) :
    IsCode H (fun w : {w : Fin n → α // level r w = a} => w.val) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ h
  have e := ord.level_eq h (hx.trans hy.symm).le (hz.trans hy.symm).le
  exact ⟨Subtype.ext e.1, Subtype.ext e.2⟩

lemma remove_linear {x y : ℝ} (hy : 0 < y) (k : ℕ)
    (h : ∀ n : ℕ, 0 < n → x^n ≤ ((n:ℝ) * k + 1) * y^n) : x ≤ y := by
  by_contra! hxy
  let a := x / y - 1
  have ha : 0 < a := sub_pos.mpr ((one_lt_div hy).mpr hxy)
  obtain ⟨n,hn⟩ := exists_nat_gt ((2 * (k:ℝ) + 1) / a^2)
  have nn : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have np : 0 < n := by exact_mod_cast nn
  have hs := (div_lt_iff₀ (pow_pos ha 2)).mp hn
  have h₀ := h (n*2) (by omega)
  rw [← div_le_iff₀ (pow_pos hy _), ← div_pow, pow_mul] at h₀
  push_cast at h₀
  have bern := one_add_mul_le_pow (a := a) (by linarith) n
  rw [show 1+a = x/y by unfold a; ring] at bern
  have aux := (pow_le_pow_left₀ (by positivity) bern 2).trans h₀
  nlinarith only [aux, mul_lt_mul_of_pos_left hs nn, nn, mul_pos nn ha]

end DirectedOrder

variable {α ι : Type} {H : Weak α} {d n : ℕ}

/-- The coordinatewise relation on words. -/
def power (H : Weak α) (d : ℕ) : Weak (Fin d → α) :=
  fun x y z => ∀ i, H (x i) (y i) (z i)

theorem capacity_power_le [Fintype α] [Nonempty α] (diag : ∀ a, H a a a) (hd : 0 < d) :
    capacity (power H d) ≤ capacity H ^ d := by
  have hp := one_le_capacity diag
  refine capacity_le (by positivity) ?_
  intro n hn ι f w h
  let v (i : ι) (t : Fin (n*d)) := Function.uncurry (w i) (finProdFinEquiv.symm t)
  have hw : IsCode H v := by
    intro i j k hk
    apply h
    intro u b
    simpa only [v, Equiv.symm_apply_apply, Function.uncurry_apply_pair] using
      hk (finProdFinEquiv (u,b))
  rw [← pow_mul, mul_comm]
  exact hw.card_le_capacity_pow diag (mul_pos hn hd)

/-- Constant score words over an ordered alphabet give the full alphabet rate. -/
theorem DirectedOrder.full [Fintype α] [Nonempty α] (diag : ∀ a, H a a a)
    {r : α → ℕ} (ord : DirectedOrder H r) :
    (Fintype.card α : ℝ) ≤ capacity H := by
  classical
  apply DirectedOrder.remove_linear (zero_lt_one.trans_le (one_le_capacity diag))
    (∑ i, DirectedOrder.score r i)
  intro n hn
  have h (i) := (ord.fiber_isCode (n := n) i).card_le_capacity_pow diag hn
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (DirectedOrder.level r (n := n))).symm
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma] at e
  rw [← Nat.cast_pow, e, Nat.cast_sum]
  apply (sum_le_sum (fun i _ => h i)).trans
  simp

/-- An ordered list of words gives a lower bound even when its ranks have ties. -/
theorem list_bound [Fintype α] [Nonempty α] [Fintype ι] (diag : ∀ a, H a a a)
    (hd : 0 < d) (w : ι → Fin d → α) (r : ι → ℕ)
    (ord : DirectedOrder (fun x y z => power H d (w x) (w y) (w z)) r) :
    (Fintype.card ι : ℝ) ≤ capacity H ^ d := by
  have hp : 0 < capacity H := zero_lt_one.trans_le (one_le_capacity diag)
  rcases isEmpty_or_nonempty ι with h | h
  · simpa using (pow_pos hp d).le
  apply (ord.full (fun i j => diag _)).trans
  apply le_trans _ (capacity_power_le diag hd)
  have hP : ∀ a, power H d a a a := fun _ _ => diag _
  apply capacity_le (zero_le_one.trans (one_le_capacity hP))
  intro n hn J f v hv
  have h' : IsCode (power H d) (fun i j => w (v i j)) := hv
  exact h'.card_le_capacity_pow hP hn

/-- Turn the successive deletion property into integer ranks. -/
theorem Reducible.ranks {G : Type} [Add G] {s : Set G} (h : Reducible s)
    (cancel : ∀ x y : G, x + x = y + y → x = y) (F : Finset G) (hF : ↑F ⊆ s) :
    ∃ r : G → ℕ, ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + z = y + y →
      r x < r y ∨ r z < r y ∨ (x = y ∧ y = z) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨u, hu, good⟩ := h F hF hne
    obtain ⟨r, hr⟩ := ih (F.erase u) (erase_ssubset hu)
      ((coe_subset.mpr (erase_subset _ _)).trans hF)
    refine ⟨fun i => if i = u then 0 else r i + 1, ?_⟩
    intro x hx y hy z hz e
    by_cases h₁ : y = u
    · subst y
      have he := good x hx z hz e
      have hh := cancel x u (by rw [← he] at e; exact e)
      exact Or.inr <| Or.inr ⟨hh, hh.symm.trans he⟩
    by_cases h₂ : x = u
    · exact Or.inl (by simp [h₁, h₂])
    by_cases h₃ : z = u
    · exact Or.inr <| Or.inl (by simp [h₁, h₃])
    simpa only [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, Nat.add_lt_add_iff_right] using
      hr x (mem_erase.mpr ⟨h₂,hx⟩) y (mem_erase.mpr ⟨h₁,hy⟩) z
        (mem_erase.mpr ⟨h₃,hz⟩) e

theorem odd_cancel {m : ℕ} (hm : Odd m) (x y : ZMod m) (h : x + x = y + y) : x = y := by
  obtain ⟨k, hk⟩ := hm
  have h₀ : (2 : ZMod m) * k + 1 = 0 := by
    simpa [hk] using (ZMod.natCast_self m)
  have hx := congrArg (fun z : ZMod m => z * x) h₀
  have hy := congrArg (fun z : ZMod m => z * y) h₀
  linear_combination hx - hy - (k : ZMod m) * h

/-- Translated odd grids will use this consequence of reducibility. -/
theorem Reducible.grid_bound {m : ℕ} [NeZero m] (hm : Odd m) (hd : 0 < d)
    {s : Set (Fin d → ZMod m)} (h : Reducible s) (F : Finset (Fin d → ZMod m))
    (hF : ↑F ⊆ s) : (F.card : ℝ) ≤ capacity (P m) ^ d := by
  obtain ⟨r,hr⟩ := h.ranks
    (fun _ _ e => funext fun i => odd_cancel hm _ _ (congrFun e i)) F hF
  rw [← Fintype.card_coe]
  apply list_bound (P_diag m) hd (fun x : F => x.val) (fun x => r x.val)
  intro x y z e
  exact (hr _ x.property _ y.property _ z.property (funext e)).imp_right
    (Or.imp_right fun ⟨e₁,e₂⟩ => ⟨Subtype.ext e₁, Subtype.ext e₂⟩)

end Shannon
