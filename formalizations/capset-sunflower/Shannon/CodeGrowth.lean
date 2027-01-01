module

public import Shannon.Products
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# From codes to capsets and sunflower-free families

For n = qm + s with s < m, concatenate q copies of a code of length m
and pad the last s positions. If the code has size M > b^m, then
(M / b^m)^q eventually exceeds b^m, hence M^q > b^n.
-/

namespace Shannon
open Filter

variable {α ι : Type} [Nonempty α] {H : Weak α} {m n q : ℕ}

/-- Concatenate q independent choices of a codeword and pad to length n. -/
theorem IsCode.concatenate {w : ι → Fin m → α} (hw : IsCode H w) (h : q * m ≤ n) :
    ∃ v : (Fin q → ι) → Fin n → α, IsCode H v := by
  let e : Fin q × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let v (x : Fin q → ι) := Function.extend e (fun i => w (x i.1) i.2)
    (fun _ => Classical.arbitrary α)
  have read (x) (i) (j) : v x (e (i, j)) = w (x i) j := e.injective.extend_apply _ _ _
  refine ⟨v, ?_⟩
  intro x y z h
  have h' (i) := hw (x i) (y i) (z i) (fun j => by simpa only [read] using h (e (i, j)))
  exact ⟨funext fun i => (h' i).1, funext fun i => (h' i).2⟩

/-- A strict lower bound for capacity gives codes in every sufficiently large dimension. -/
theorem eventually_large_codes {b : ℝ} (hb : 1 ≤ b) (h : b < capacity H) :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
      IsCode H w ∧ b ^ n < (Fintype.card ι : ℝ) := by
  obtain ⟨_, ⟨m, hm, ι, f, w, hw, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup (s := rates H) ⟨1, one_mem_rates H⟩ h
  have hp : 0 < b := one_pos.trans_le hb
  have gain := pow_lt_pow_left₀ hr hp.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at gain
  have hg := (one_lt_div (pow_pos hp m)).mpr gain
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b ^ m) hg
  refine eventually_atTop.mpr ⟨k * m, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hw.concatenate (Nat.div_mul_le_self n m)
  refine ⟨_, inferInstance, v, hv, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hs := hk.trans_le (pow_le_pow_right₀ hg.le ((Nat.le_div_iff_mul_le hm).mpr hn))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hs
  apply lt_of_le_of_lt (pow_le_pow_right₀ hb (Nat.lt_mul_div_succ n hm).le)
  rwa [pow_mul, pow_succ']

/-- In characteristic three, x + y + z = 0 and x + z = 2y give the same test.
The indices of a codeword still have to be unique. -/
theorem isCode_iff_threeAPFree (w : ι → Fin n → ZMod 3) :
    IsCode C3 w ↔ Function.Injective w ∧ ThreeAPFree (Set.range w) := by
  have test : ∀ a b c : Fin 3, C3 a b c ↔ a + c = b + b := by unfold C3; decide
  refine ⟨fun h => ⟨h.injective C3_diag, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ he
    exact congrArg w (h i j k fun t => (test _ _ _).2 (congrFun he t)).1
  · rintro ⟨inj, h⟩ i j k e
    have he : w i + w k = w j + w j := funext fun t => (test _ _ _).1 (e t)
    have hij := h ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ he
    rw [hij] at he
    exact ⟨inj hij, inj (add_left_cancel he.symm)⟩

/-- Any strict lower bound on the capacity gives capsets in all large dimensions. -/
theorem eventually_large_capsets {b : ℝ} (hb : 1 ≤ b) (h : b < capacity C3) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 3), ThreeAPFree s ∧ b ^ n < s.ncard := by
  apply (eventually_large_codes hb h).mono
  rintro n ⟨ι, f, w, hw, hsize⟩
  obtain ⟨inj, free⟩ := (isCode_iff_threeAPFree w).mp hw
  refine ⟨Set.range w, free, ?_⟩
  rwa [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]

end Shannon

/-!
## Indicator words and admissible words

Triples with a repeated index account for injectivity or the antichain
condition. Triples with distinct indices give the other obstruction.
-/

namespace Shannon
variable {ι α : Type} {n : ℕ}

private lemma tests (H : Weak α) (w : ι → Fin n → α) (R : ι → ι → Prop)
    (rotate : ∀ a b c, H a b c → H b c a)
    (pair : ∀ i j, (∀ t, H (w i t) (w i t) (w j t)) ↔ R i j) :
    IsCode H w ↔ (∀ i j, R i j → i = j) ∧
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → ¬∀ t, H (w i t) (w j t) (w k t) := by
  constructor
  · intro h
    exact ⟨fun i j hij => (h i i j ((pair i j).mpr hij)).2,
      fun i j k hij _ _ e => hij (h i j k e).1⟩
  rintro ⟨h, g⟩ i j k e
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, h i k ((pair i k).mp e)⟩
  by_cases hjk : j = k
  · subst k
    exact ⟨(h j i ((pair j i).mp fun t => rotate _ _ _ (e t))).symm, rfl⟩
  by_cases hki : k = i
  · subst k
    exact (hij (h i j ((pair i j).mp fun t => rotate _ _ _ (rotate _ _ _ (e t))))).elim
  exact (g i j k hij hjk hki e).elim

/-- The set encoded by a binary indicator word. -/
def ones (x : Fin n → Fin 2) := {t | x t = 1}

theorem sunflower_iff (w : ι → Fin n → Fin 2) :
    IsCode S2 w ↔ (∀ i j, ones (w i) ⊆ ones (w j) → i = j) ∧
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      ¬(ones (w i) ∩ ones (w j) = ones (w j) ∩ ones (w k) ∧
        ones (w j) ∩ ones (w k) = ones (w k) ∩ ones (w i)) := by
  have pair (i j) : (∀ t, S2 (w i t) (w i t) (w j t)) ↔ ones (w i) ⊆ ones (w j) := by
    rw [Set.subset_def]
    exact forall_congr' fun _ =>
      (show ∀ a b, S2 a a b ↔ (a = 1 → b = 1) by unfold S2; decide) _ _
  have weak (i j k) : (∀ t, S2 (w i t) (w j t) (w k t)) ↔
      ones (w i) ∩ ones (w j) = ones (w j) ∩ ones (w k) ∧
      ones (w j) ∩ ones (w k) = ones (w k) ∩ ones (w i) := by
    simp only [Set.ext_iff, Set.mem_inter_iff, ones, Set.mem_ofPred_eq, ← forall_and]
    exact forall_congr' fun _ => (show ∀ a b c, S2 a b c ↔
      ((a = 1 ∧ b = 1) ↔ (b = 1 ∧ c = 1)) ∧ ((b = 1 ∧ c = 1) ↔ (c = 1 ∧ a = 1))
        by unfold S2; decide) _ _ _
  rw [tests S2 w _ (by unfold S2; decide) pair]
  simp only [weak]

/-- The last condition is a permutation of 001, 002 or 012. -/
theorem admissible_iff (w : ι → Fin n → Fin 3) :
    IsCode (Ak 2) w ↔ (∀ i j, {t | w i t = 0} ⊆ {t | w j t = 0} → i = j) ∧
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → ∃ t,
        (w i t = 0 ∧ w j t ≠ w k t) ∨ (w j t = 0 ∧ w i t ≠ w k t) ∨
        (w k t = 0 ∧ w i t ≠ w j t) := by
  have pair (i j) : (∀ t, Ak 2 (w i t) (w i t) (w j t)) ↔
      {t | w i t = 0} ⊆ {t | w j t = 0} := by
    rw [Set.subset_def]
    exact forall_congr' fun _ =>
      (show ∀ a b, Ak 2 a a b ↔ (a = 0 → b = 0) by unfold Ak; decide) _ _
  have weak : ∀ a b c, (¬Ak 2 a b c) ↔
      (a = 0 ∧ b ≠ c) ∨ (b = 0 ∧ a ≠ c) ∨ (c = 0 ∧ a ≠ b) := by unfold Ak; decide
  rw [tests (Ak 2) w _ (by unfold Ak; decide) pair]
  simp only [not_forall, weak]

end Shannon

/-!
## Ordinary sunflower-free families

The antichain condition costs at most a factor n+1. Partition the family by
set size and apply the code bound on each uniform layer separately.
-/

namespace Shannon
open Filter
variable {ι : Type} {n : ℕ}

/-- A family of distinct sets without a three-petal sunflower. -/
def SunflowerFree (F : ι → Set (Fin n)) : Prop :=
  Function.Injective F ∧ ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
    ¬(F i ∩ F j = F j ∩ F k ∧ F j ∩ F k = F k ∩ F i)

theorem IsCode.sunflowerFree {w : ι → Fin n → Fin 2} (hw : IsCode S2 w) :
    SunflowerFree (fun i => ones (w i)) := by
  obtain ⟨a, g⟩ := (sunflower_iff w).mp hw
  exact ⟨fun i j e => a i j (le_of_eq e), g⟩

/-- The upper bound holds without any antichain assumption. -/
theorem SunflowerFree.card_le [Fintype ι] {F : ι → Set (Fin n)}
    (h : SunflowerFree F) (hn : 0 < n) :
    (Fintype.card ι : ℝ) ≤ (n + 1 : ℝ) * capacity S2 ^ n := by
  classical
  let r (i : ι) : Fin (n + 1) := ⟨(F i).ncard, Nat.lt_succ_of_le (by
    simpa using (F i).ncard_le_card)⟩
  have layer (d : Fin (n + 1)) : (Fintype.card {i // r i = d} : ℝ) ≤ capacity S2 ^ n := by
    let w (i : {i // r i = d}) (t : Fin n) : Fin 2 := if t ∈ F i then 1 else 0
    have read (i) : ones (w i) = F i := by ext; simp [ones, w]
    suffices hw : IsCode S2 w from hw.card_le_capacity_pow (by unfold S2; decide) hn
    rw [sunflower_iff]
    simp only [read]
    refine ⟨fun i j hij => Subtype.ext (h.1 (Set.eq_of_subset_of_ncard_le hij ?_)), ?_⟩
    · exact (congrArg Fin.val (j.property.trans i.property.symm)).le
    · exact fun i j k hij hjk hki => h.2 i j k (hij ∘ Subtype.ext) (hjk ∘ Subtype.ext)
        (hki ∘ Subtype.ext)
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv r).symm, Fintype.card_sigma, Nat.cast_sum]
  exact (Finset.sum_le_sum (fun d _ => layer d)).trans_eq (by simp)

/-- A strict bound supplies ordinary sunflower-free families in every large dimension. -/
theorem eventually_large_sunflower_free_families {b : ℝ} (hb : 1 ≤ b) (h : b < capacity S2) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Set (Set (Fin n)), b ^ n < F.ncard ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → B ≠ C → C ≠ A →
        ¬(A ∩ B = B ∩ C ∧ B ∩ C = C ∩ A) := by
  apply (eventually_large_codes hb h).mono
  rintro n ⟨ι, f, w, hw, hsize⟩
  obtain ⟨inj, free⟩ := hw.sunflowerFree
  let W i := ones (w i)
  refine ⟨Set.range W, ?_, ?_⟩
  · rwa [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hki
    exact free i j k (hij ∘ congrArg W) (hjk ∘ congrArg W) (hki ∘ congrArg W)

end Shannon
