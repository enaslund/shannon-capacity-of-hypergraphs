module

public import SevaLev.Codes

/-!
# Weighted capacity

The mass of a code is the sum of its word weights. The sum over all
words bounds every code, so taking a supremum loses no finite inequality.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lev

section
variable {α T ι : Type} {H : Weak α} {u : α → ℝ}

def mass [Fintype T] [Fintype ι] (u : α → ℝ) (w : ι → T → α) :=
  ∑ i, ∏ t, u (w i t)

lemma mass_nonneg [Fintype T] [Fintype ι] (hu : ∀ x, 0 ≤ u x) (w : ι → T → α) :
    0 ≤ mass u w :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hu _

lemma all_words [Fintype T] [DecidableEq T] [Fintype α] (u : α → ℝ) :
    (∑ v : T → α, ∏ t, u (v t)) = (∑ x, u x) ^ Fintype.card T := by
  rw [← Fintype.prod_sum (fun (_ : T) (x : α) => u x)]
  simp

section
variable [Fintype α]

lemma mass_le_total [Fintype T] [Fintype ι] (d : ∀ x, H x x x) (hu : ∀ x, 0 ≤ u x)
    {w : ι → T → α} (hw : IsCode H w) :
    mass u w ≤ (∑ x, u x) ^ Fintype.card T := by
  classical
  rw [← all_words]
  let e : ι ↪ (T → α) := ⟨w, hw.injective d⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
    (f := fun v => ∏ t, u (v t)) (fun _ _ _ => Finset.prod_nonneg fun _ _ => hu _)
  rw [Finset.sum_map] at h
  exact h

lemma weighted_bounded (d : ∀ x, H x x x) (hu : ∀ x, 0 ≤ u x) :
    BddAbove (weightedRates H u) := by
  refine ⟨∑ x, u x, ?_⟩
  rintro r ⟨n, hn, ι, f, w, hw, rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' (Finset.sum_nonneg fun _ _ => hu _)
  change (mass u w ^ (n⁻¹ : ℝ)) ^ n ≤ _
  rw [Real.rpow_inv_natCast_pow (mass_nonneg hu w) hn.ne']
  simpa only [Fintype.card_fin] using mass_le_total d hu hw

/-- We allow empty coordinate sets in substitutions. -/
lemma mass_bound [Fintype T] [Fintype ι] (d : ∀ x, H x x x) (hu : ∀ x, 0 ≤ u x)
    {w : ι → T → α} (hw : IsCode H w) :
    mass u w ≤ weightedCapacity H u ^ Fintype.card T := by
  by_cases hn : Fintype.card T = 0
  · simpa [hn] using mass_le_total d hu hw
  let e := (Fintype.equivFin T).symm
  have h : mass u w ^ ((Fintype.card T : ℝ)⁻¹) ≤ weightedCapacity H u := by
    apply le_csSup (weighted_bounded d hu)
    refine ⟨_, Nat.pos_of_ne_zero hn, ι, inferInstance, fun i t => w i (e t), ?_, ?_⟩
    · exact fun i j k h => hw i j k (e.surjective.forall.mpr h)
    · simp only [mass, fun i => e.prod_comp (fun t => u (w i t))]
  have k := pow_le_pow_left₀ (Real.rpow_nonneg (mass_nonneg hu w) _) h (Fintype.card T)
  rwa [Real.rpow_inv_natCast_pow (mass_nonneg hu w) hn] at k

end

lemma unit_weights (H : Weak α) : weightedCapacity H (fun _ => 1) = capacity H := by
  simp [weightedCapacity, weightedRates, capacity, rates]

lemma S2_diag : ∀ a, S2 a a a := by unfold S2; decide

lemma bin_nonneg {z : ℝ} (hz : 0 < z) : ∀ i, 0 ≤ ![(1 : ℝ), z] i := by
  intro i
  fin_cases i
  · exact zero_le_one
  · exact hz.le

lemma singleton_rate (H : Weak α) (u : α → ℝ) (x : α) : u x ∈ weightedRates H u := by
  refine ⟨1, by decide, Unit, inferInstance, fun _ _ => x,
    fun _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  simp

lemma sunflower_ge {z : ℝ} (hz : 0 < z) : z ≤ sunflower 1 z :=
  le_csSup (weighted_bounded S2_diag (bin_nonneg hz)) (singleton_rate S2 ![1, z] 1)

end

/-!
## Rates valid in every length

A fixed positive prefactor allows padding to arbitrary lengths. This
form of a lower bound is useful when a letter occurs an unknown number
of times in a word. Closed inequalities for such rates pass to the
supremum.
-/

variable {α β T : Type} {H : Weak α} {Q : Weak β} {u : α → ℝ} {v : β → ℝ}
  {p : α → Prop} {q : β → Prop} {r s : ℝ}

/-- An indexed code on a set of positions T with letters restricted by p. -/
structure Codebook (H : Weak α) (p : α → Prop) (T : Type) where
  ι : Type
  [fin : Fintype ι]
  word : ι → T → α
  code : IsCode H word
  inside : ∀ i t, p (word i t)

attribute [instance] Codebook.fin

/-- A rate on the letters satisfying p, up to a length-independent factor. -/
def Supports (H : Weak α) (u : α → ℝ) (p : α → Prop) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c : ℝ, 0 < c ∧ ∀ (T : Type) [Fintype T],
    ∃ b : Codebook H p T, c * r ^ Fintype.card T ≤ mass u b.word

abbrev WeightedRate (H : Weak α) (u : α → ℝ) := Supports H u (fun _ => True)
abbrev Rate (H : Weak α) := WeightedRate H (fun _ => 1)

lemma remove_factor {b c : ℝ} (hb : 0 < b) (h : ∀ n : ℕ, r^n ≤ c * b^n) : r ≤ b := by
  by_contra! hr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c ((one_lt_div hb).mpr hr)
  rw [div_pow, lt_div_iff₀ (pow_pos hb n)] at hn
  exact hn.not_ge (h n)

namespace Supports

lemma bound {b : ℝ} (h : Supports H u p r) (hb : 0 < b)
    (test : ∀ (T : Type) [Fintype T] (a : Codebook H p T), mass u a.word ≤ b ^ Fintype.card T) :
    r ≤ b := by
  obtain ⟨_, c, hc, ha⟩ := h
  apply remove_factor (c := c⁻¹) hb
  intro n
  obtain ⟨a, e⟩ := ha (Fin n)
  have h' := e.trans (test _ a)
  rwa [Fintype.card_fin, mul_comm c, ← le_div_iff₀ hc, div_eq_inv_mul] at h'

lemma lower (h : Supports H u p r) (hs : 0 ≤ s) (e : s ≤ r) : Supports H u p s := by
  obtain ⟨_, c, hc, ha⟩ := h
  refine ⟨hs, c, hc, fun T _ => ?_⟩
  obtain ⟨b, hb⟩ := ha T
  exact ⟨b, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs e _) hc.le).trans hb⟩

lemma point {x : α} (hx : p x) (hs : 0 ≤ s) (he : u x = s) : Supports H u p s := by
  refine ⟨hs, 1, one_pos, fun T _ =>
    ⟨⟨Unit, fun _ _ => x, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => hx⟩, ?_⟩⟩
  simp [mass, he]

lemma embed (h : Supports H u p r) (f : α → β) (inc : ∀ x, p x → q (f x))
    (read : ∀ x y z, p x → p y → p z → Q (f x) (f y) (f z) → H x y z)
    (cost : ∀ x, p x → v (f x) = u x) : Supports Q v q r := by
  obtain ⟨hr, c, hc, ha⟩ := h
  refine ⟨hr, c, hc, fun T _ => ?_⟩
  obtain ⟨b, hb⟩ := ha T
  refine ⟨⟨b.ι, fun i t => f (b.word i t), ?_, fun i t => inc _ (b.inside i t)⟩, ?_⟩
  · exact fun i j k h => b.code i j k fun t =>
      read _ _ _ (b.inside i t) (b.inside j t) (b.inside k t) (h t)
  · simpa only [mass, fun i t => cost _ (b.inside i t)] using hb

lemma scale (h : Supports H u p r) (hs : 0 ≤ s) :
    Supports H (fun x => s * u x) p (s * r) := by
  obtain ⟨hr, c, hc, ha⟩ := h
  refine ⟨mul_nonneg hs hr, c, hc, fun T _ => ?_⟩
  obtain ⟨b, hb⟩ := ha T
  refine ⟨b, ?_⟩
  simp only [mass, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Finset.mul_sum, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg hs _)

/-- Repeat a fixed code and pad the unused positions with a letter of weight 1. -/
lemma of_rate {x : α} (hx : u x = 1) (hu : ∀ a, 0 ≤ u a)
    (h : r ∈ weightedRates H u) : WeightedRate H u r := by
  obtain ⟨m, hm, ι, f, w, hw, he⟩ := h
  have hr : 0 ≤ r := he.symm ▸ Real.rpow_nonneg (mass_nonneg hu w) _
  have eq : r ^ m = mass u w := by
    rw [he]
    exact Real.rpow_inv_natCast_pow (mass_nonneg hu w) hm.ne'
  rcases le_total r 1 with e | e
  · exact (point trivial zero_le_one hx).lower hr e
  classical
  refine ⟨hr, (r ^ m)⁻¹, inv_pos.mpr (pow_pos (one_pos.trans_le e) m), fun T _ => ?_⟩
  let n := Fintype.card T
  let q := n / m
  let E := Fintype.equivOfCardEq (α := T) (β := (Fin q × Fin m) ⊕ Fin (n % m))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact (Nat.div_add_mod n m).symm.trans (by rw [Nat.mul_comm m]))
  let v (i : Fin q → ι) := Sum.elim (fun a : Fin q × Fin m => w (i a.1) a.2)
    (fun _ : Fin (n % m) => x)
  refine ⟨⟨Fin q → ι, fun i t => v i (E t), ?_, fun _ _ => trivial⟩, ?_⟩
  · intro i j k h
    have hj (a : Fin q) := hw (i a) (j a) (k a) fun b => by
      simpa only [E.apply_symm_apply, v, Sum.elim_inl] using h (E.symm (.inl (a, b)))
    exact ⟨funext fun a => (hj a).1, funext fun a => (hj a).2⟩
  · have key : (r ^ m)⁻¹ * r ^ n ≤ mass u w ^ q := by
      rw [← eq, inv_mul_le_iff₀ (pow_pos (one_pos.trans_le e) m), ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ e (Nat.lt_mul_div_succ n hm).le
    refine key.trans_eq ?_
    change mass u w ^ q = ∑ i, ∏ t : T, u (v i (E t))
    simp only [fun i => E.prod_comp (fun t => u (v i t)), Fintype.prod_sum_type, v,
      Sum.elim_inl, Sum.elim_inr, hx, Finset.prod_const_one, mul_one, Fintype.prod_prod_type]
    rw [← Fintype.prod_sum (fun (_ : Fin q) (i : ι) => ∏ t, u (w i t))]
    simp [mass]

end Supports

/-- Pass a closed inequality from supported rates to capacity. -/
lemma at_capacity [Fintype α] [Nonempty α] (d : ∀ x, H x x x) {P : ℝ → Prop}
    (cl : IsClosed {r | P r}) (test : ∀ r, Rate H r → P r) : P (capacity H) := by
  rw [← unit_weights]
  obtain ⟨x⟩ := ‹Nonempty α›
  exact cl.closure_subset_iff.mpr (fun _ h => test _ (Supports.of_rate (x := x) rfl
    (fun _ => zero_le_one) h)) (csSup_mem_closure ⟨_, singleton_rate _ _ x⟩
      (weighted_bounded d (fun _ => zero_le_one)))

lemma at_sunflower {z : ℝ} (hz : 0 < z) {P : ℝ → Prop}
    (cl : IsClosed {r | P r}) (test : ∀ r, WeightedRate S2 ![1,z] r → P r) : P (sunflower 1 z) :=
  cl.closure_subset_iff.mpr (fun _ h => test _ (Supports.of_rate (x := 0) rfl
    (bin_nonneg hz) h)) (csSup_mem_closure ⟨_, singleton_rate _ _ 0⟩
      (weighted_bounded S2_diag (bin_nonneg hz)))

end Shannon.Lev
