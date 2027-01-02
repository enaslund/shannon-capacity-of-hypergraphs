module

public import F5Four.Labels
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Fractional label covers

A letter can pass many tests. A label specifies one passing test.
A greedy choice covers half the letters at cost at most twice the
reciprocal of the minimum pass probability. On taking powers, groups
with a common frequency vector have a common probability. The number
of these groups grows only polynomially.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset Real Filter Topology
open scoped Classical

variable {I J U L : Type} {n : ℕ}

/-- Joint weights dominated by a single distribution on tests. The
support of each row gives the tests available to the corresponding object. -/
structure Tests (J L : Type) [Fintype L] where
  prob : L → ℝ
  nn : ∀ t, 0 ≤ prob t
  total : ∑ t, prob t = 1
  wt : J → L → ℝ
  nonneg : ∀ a t, 0 ≤ wt a t
  le : ∀ a t, wt a t ≤ prob t

variable [Fintype L] (T : Tests J L)

def Tests.mass (a : J) := ∑ t, T.wt a t

lemma Tests.mass_nn (a : J) : 0 ≤ T.mass a := sum_nonneg fun _ _ => T.nonneg _ _

lemma Tests.mass_le (a : J) : T.mass a ≤ 1 :=
  (sum_le_sum fun t _ => T.le a t).trans_eq T.total

/-- Opposite pairs need only share *some* available test. -/
def Tests.Valid (w : J → Word n) (u v : J → U) : Prop :=
  ∀ a b c d, Line (w a) (w b) (w c) (w d) →
    (∃ t, 0 < T.wt a t ∧ 0 < T.wt c t) →
    (∃ t, 0 < T.wt b t ∧ 0 < T.wt d t) → Recovers u v a b c d

private lemma Tests.step (s : Finset J) {δ : ℝ} (h : ∀ a ∈ s, δ ≤ T.mass a) :
    ∃ t, s.card * δ ≤ ((s.filter fun a => 0 < T.wt a t).card : ℝ) := by
  by_contra! bad
  have l : (s.card : ℝ) * δ ≤ ∑ t, T.prob t * ((s.filter fun a => 0 < T.wt a t).card : ℝ) := by
    calc
      _ = ∑ _a ∈ s, δ := by simp
      _ ≤ ∑ a ∈ s, T.mass a := sum_le_sum h
      _ = ∑ t, ∑ a ∈ s, T.wt a t := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        rw [← sum_boole, mul_sum]
        refine sum_le_sum fun a _ => ?_
        split
        · rw [mul_one]; exact T.le _ _
        · rw [mul_zero]; exact le_of_not_gt ‹_›
  obtain ⟨t, _, ht⟩ := (sum_pos_iff_of_nonneg (fun t _ => T.nn t)).mp
    (by rw [T.total]; exact one_pos : 0 < ∑ t, T.prob t)
  have p := sum_lt_sum (s := univ)
    (f := fun t => T.prob t * ((s.filter fun a => 0 < T.wt a t).card : ℝ))
    (g := fun t => T.prob t * (s.card * δ))
    (fun t _ => mul_le_mul_of_nonneg_left (bad t).le (T.nn _))
    ⟨t, mem_univ t, mul_lt_mul_of_pos_left (bad t) ht⟩
  rw [← sum_mul, T.total, one_mul] at p
  exact (not_lt_of_ge l) p

private lemma Tests.cover (s : Finset J) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ a ∈ s, δ ≤ T.mass a) (m : ℕ) :
    ∃ (b : Finset L) (r : Finset J), b.card ≤ m ∧ r ⊆ s ∧
      (∀ a ∈ r, ∃ t ∈ b, 0 < T.wt a t) ∧
      ((s.card : ℝ) ≤ 2 * r.card ∨ m * δ * s.card ≤ (2 : ℝ) * r.card) := by
  induction m with
  | zero => exact ⟨∅, ∅, by simp⟩
  | succ m ih =>
    obtain ⟨b, r, hb, hr, hw, ht⟩ := ih
    by_cases e : (s.card : ℝ) ≤ 2 * r.card
    · exact ⟨b, r, hb.trans m.le_succ, hr, hw, .inl e⟩
    obtain ⟨t, hg⟩ := T.step (s \ r) fun a ha => h a (mem_sdiff.mp ha).1
    let z := (s \ r).filter fun a => 0 < T.wt a t
    have d : Disjoint z r :=
      disjoint_left.mpr fun a ha => (mem_sdiff.mp (mem_filter.mp ha).1).2
    refine ⟨insert t b, z ∪ r, (card_insert_le _ _).trans (Nat.succ_le_succ hb),
      union_subset (fun a ha => (mem_sdiff.mp (mem_filter.mp ha).1).1) hr, ?_, .inr ?_⟩
    · intro a ha
      rcases mem_union.mp ha with ha|ha
      · exact ⟨t, mem_insert_self _ _, (mem_filter.mp ha).2⟩
      obtain ⟨t', ht', h'⟩ := hw a ha
      exact ⟨t', mem_insert_of_mem ht', h'⟩
    · rw [card_union_of_disjoint d, Nat.cast_succ, Nat.cast_add]
      have f : ((s \ r).card : ℝ) + r.card = s.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hr
      have p : (s.card : ℝ) ≤ 2 * (s \ r).card := by linarith
      change _ ≤ (z.card : ℝ) at hg
      linarith only [hg, ht.resolve_left e, mul_le_mul_of_nonneg_right p hδ.le]

variable {T} {w : J → Word n} {u v : J → U}

private lemma Tests.Valid.coarse [Fintype U] [Nonempty U] (h : T.Valid w u v)
    (hp : 0 < price) (s : Finset J) {δ : ℝ} (hs : ∀ a ∈ s, T.mass a = δ) :
    s.card * δ ^ price ≤ 4 * (theta54 ^ n * (size U ^ 2) ^ (1 - price)) := by
  have ht := theta_pos
  have hu := size_pos U
  rcases s.eq_empty_or_nonempty with e|⟨a, ha⟩
  · simp only [e, card_empty, Nat.cast_zero, zero_mul]; positivity
  have hd := (T.mass_nn a).trans_eq (hs a ha)
  have d := (hs a ha).symm.le.trans (T.mass_le a)
  rcases hd.eq_or_lt with e|e
  · rw [← e, zero_rpow hp.ne', mul_zero]; positivity
  obtain ⟨b, r, hb, _, hr, hsr⟩ := T.cover s e (fun a h => (hs a h).ge) ⌈1/δ⌉₊
  have z : (s.card : ℝ) ≤ 2 * r.card := by
    apply hsr.elim id
    have q := (div_le_iff₀ e).mp (Nat.le_ceil (1/δ))
    exact le_trans (le_mul_of_one_le_left (by positivity) q)
  choose f hf hf' using hr
  have p : Carrier (fun i : r => w i) (fun i => u i.val) (fun i => v i.val)
      (fun i => (⟨f i i.property, hf i i.property⟩ : b)) := by
    intro i j k l g h₁ h₂
    have e₁ : f i i.property = f k k.property := congrArg Subtype.val h₁
    have e₂ : f j j.property = f l l.property := congrArg Subtype.val h₂
    have q := h _ _ _ _ g ⟨_, hf' i i.property, by rw [e₁]; exact hf' k k.property⟩
      ⟨_, hf' j j.property, by rw [e₂]; exact hf' l l.property⟩
    exact ⟨q.1, q.2.1, fun e => ⟨(q.2.2 e).1, (q.2.2 e).2.1, fun t =>
      let c := (q.2.2 e).2.2 t
      ⟨Subtype.ext c.1, Subtype.ext c.2.1, Subtype.ext c.2.2⟩⟩⟩
  have b2 : size b * δ ≤ 2 := by
    rw [size, Fintype.card_coe]
    have le := (Nat.cast_le (α := ℝ)).mpr hb
    have b' := le.trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/δ)).le
    linarith only [mul_le_mul_of_nonneg_right b' e.le, div_mul_cancel₀ (1 : ℝ) e.ne', d]
  have b3 : (size b * δ) ^ price ≤ 2 :=
    (Real.rpow_le_rpow (by positivity) b2 hp.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) price_le).trans_eq
        (Real.rpow_one _))
  have le := p.le
  rw [show size r = r.card by simp [size]] at le
  calc
    _ ≤ (2 * (theta54 ^ n * size b ^ price * (size U ^ 2) ^ (1 - price))) * δ ^ price :=
      mul_le_mul_of_nonneg_right (z.trans (by gcongr)) (by positivity)
    _ = 2 * (theta54 ^ n * (size U ^ 2) ^ (1 - price)) * (size b * δ) ^ price := by
      rw [Real.mul_rpow (by positivity) e.le]; ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left b3 (by positivity)).trans_eq
      ring

lemma sum_words {A : Type} [Fintype A] (m : ℕ) (f : A → ℝ) :
    ∑ x : Fin m → A, ∏ i, f (x i) = (∑ a, f a) ^ m := by
  simpa using (Fintype.prod_sum (κ := fun _ : Fin m => A) (fun _ a => f a)).symm

def Tests.power (T : Tests J L) (m : ℕ) : Tests (Fin m → J) (Fin m → L) where
  prob t := ∏ i, T.prob (t i)
  nn _ := prod_nonneg fun _ _ => T.nn _
  total := by rw [sum_words, T.total, one_pow]
  wt a t := ∏ i, T.wt (a i) (t i)
  nonneg _ _ := prod_nonneg fun _ _ => T.nonneg _ _
  le _ _ := Finset.prod_le_prod₀ (fun _ _ => T.nonneg _ _) (fun _ _ => T.le _ _)

lemma Tests.mass_power (m : ℕ) (a : Fin m → J) :
    (T.power m).mass a = ∏ i, T.mass (a i) :=
  (Fintype.prod_sum (κ := fun _ : Fin m => L) (fun i t => T.wt (a i) t)).symm

lemma Tests.Valid.power (h : T.Valid w u v) (m : ℕ) :
    (T.power m).Valid (concat w) (fun a => u ∘ a) (fun a => v ∘ a) := by
  have nz {a t} (e : 0 < (T.power m).wt a t) (i : Fin m) : 0 < T.wt (a i) (t i) := by
    apply lt_of_le_of_ne (T.nonneg _ _)
    intro he
    exact e.ne' (prod_eq_zero (mem_univ i) he.symm)
  rintro a b c d l ⟨t, ha, hc⟩ ⟨s, hb, hd⟩
  have q i := h _ _ _ _ (l.read i) ⟨_, nz ha i, nz hc i⟩ ⟨_, nz hb i, nz hd i⟩
  refine ⟨funext fun i => (q i).1, funext fun i => (q i).2.1, fun hu => ?_⟩
  have y i := (q i).2.2 (congrFun hu i)
  refine ⟨funext fun i => (y i).1, funext fun i => (y i).2.1, fun hv => ?_⟩
  have z i := (y i).2.2 (congrFun hv i)
  exact ⟨funext fun i => (z i).1, funext fun i => (z i).2.1, funext fun i => (z i).2.2⟩

private lemma remove_poly {x y : ℝ} (hy : 0 < y) (k : ℕ)
    (h : ∀ m : ℕ, x ^ m ≤ (m + 1 : ℝ)^k * (4 * y^m)) : x ≤ y := by
  by_contra! e
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k ((one_lt_div hy).mpr e)).const_mul
    (4 * (2 : ℝ)^k)
  rw [mul_zero] at t
  obtain ⟨m, hm, ht⟩ := ((eventually_ge_atTop 1).and
    (t.eventually (gt_mem_nhds (zero_lt_one' ℝ)))).exists
  rw [← mul_div_assoc, div_lt_one (by have := hy.trans e; positivity), div_pow,
    lt_div_iff₀ (by positivity)] at ht
  apply (not_le_of_gt ht)
  apply (h m).trans
  have h1 : (m : ℝ) + 1 ≤ 2 * m := by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  rw [show 4 * (2 : ℝ)^k * m^k * y^m = (2 * (m : ℝ))^k * (4 * y^m) by rw [mul_pow]; ring]
  gcongr

/-- Fractional test inequality, with no covering constant or loss from rounding. -/
theorem Tests.Valid.le [Fintype J] [Fintype U] [Nonempty U] (h : T.Valid w u v) (hp : 0 < price) :
    ∑ a, T.mass a ^ price ≤ theta54 ^ n * (size U ^ 2) ^ (1 - price) := by
  have ht := theta_pos
  have hu := size_pos U
  apply remove_poly (by positivity) (Fintype.card J)
  intro m
  let counts (a : Fin m → J) (j : J) : Fin (m+1) :=
    ⟨#{i | a i = j}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp))⟩
  let mass (c : J → Fin (m+1)) := ∏ j, T.mass j ^ (c j).val
  have e (a : Fin m → J) : (T.power m).mass a = mass (counts a) := by
    rw [Tests.mass_power]
    simpa only [prod_const] using
      (prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := a)
        (fun i _ => mem_univ _) T.mass).symm
  let s (c : J → Fin (m+1)) := univ.filter fun a => counts a = c
  have b (c : J → Fin (m+1)) :
      ∑ a ∈ s c, ∏ i, T.mass (a i) ^ price ≤
        4 * (theta54 ^ n * (size U ^ 2) ^ (1 - price)) ^ m := by
    have q (a) (ha : a ∈ s c) : (T.power m).mass a = mass c :=
      (e a).trans (congrArg mass (mem_filter.mp ha).2)
    have g := (h.power m).coarse hp _ q
    rw [size_fun, mul_comm m n, pow_mul, pow_right_comm (size U),
      ← Real.rpow_pow_comm (by positivity), ← mul_pow] at g
    refine le_trans (le_of_eq ?_) g
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a ha => (Real.finsetProd_rpow univ (fun i => T.mass (a i))
      (fun _ _ => T.mass_nn _) _).trans (by rw [← Tests.mass_power, q a ha])
  rw [← sum_words, ← sum_fiberwise univ counts]
  apply (sum_le_sum (fun c _ => b c)).trans_eq
  simp

lemma positive_price (h : theta54 < 5) : 0 < price := by
  apply price_nn.lt_of_ne
  intro e
  have q : Pack (fun i : F => (fun _ : Fin 1 => i)) id := by
    rintro a b _ _ l (rfl : a = _) (rfl : b = _)
    have t : ∀ a b : F, b = b + (b - a) → a = b := by decide +kernel
    exact ⟨t _ _ (congrFun l.1 0), rfl, t _ _ (congrFun l.1 0)⟩
  have z := q.le
  rw [← e, Real.rpow_zero, mul_one, pow_one] at z
  exact h.not_ge (by simpa [size, F, ZMod.card] using z)

end Shannon.Four
