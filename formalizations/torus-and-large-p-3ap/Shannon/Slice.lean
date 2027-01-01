module

public import Shannon.Growth
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Polynomial upper bound

We contract the progression tensor in all three variables with weights
annihilating low-degree monomials. Two disjoint spanning sets let us use
the same weights twice and keep exactly one term on the diagonal.
-/

open Finset

namespace Shannon.PolynomialBound

variable {K ι δ : Type} [Field K] [Fintype ι] [Fintype δ]

private lemma basis_subset (v : ι → δ → K) (s : Finset ι) :
    ∃ t ⊆ s, t.card ≤ Fintype.card δ ∧ ∀ i ∈ s, v i ∈ Submodule.span K (v '' ↑t) := by
  classical
  obtain ⟨b, hb, -, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K v) (Set.empty_subset (↑s : Set ι))
  lift b to Finset ι using b.toFinite
  refine ⟨b, coe_subset.mp hb, ?_, fun i h => hs (Set.mem_image_of_mem v h)⟩
  simpa only [Module.finrank_pi, Finset.coe_sort_coe, Fintype.card_coe] using
    LinearIndependent.fintype_card_le_finrank hi

omit [Fintype δ] in
private lemma weights (v : ι → δ → K) (t : Finset ι) (j : ι)
    (hj : j ∉ t) (h : v j ∈ Submodule.span K (v '' ↑t)) :
    ∃ a : ι → K, a j = 1 ∧ (∀ i, i ≠ j → i ∉ t → a i = 0) ∧
      ∀ k, ∑ i, a i * v i k = 0 := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun K).mp h
  let w := fun i => if hi : i ∈ t then c ⟨i, hi⟩ else 0
  refine ⟨fun i => (if i = j then 1 else 0) - w i, by simp [w, hj],
    fun i hi ht => by simp [w, hi, ht], ?_⟩
  intro k
  have he : ∑ i, w i * v i k = v j k := by
    rw [← sum_subset (subset_univ t) (fun i _ hi => by simp [w, hi]),
      sum_subtype t (p := (· ∈ t)) (F := inferInstance) (fun _ => Iff.rfl)]
    simpa [Finset.sum_apply, w] using congrFun hc k
  simp [sub_mul, sum_sub_distrib, ite_mul, he]

private lemma annihilators (v : ι → δ → K) (h : 2 * Fintype.card δ < Fintype.card ι) :
    ∃ a b : ι → K, (∀ k, ∑ i, a i * v i k = 0) ∧ (∀ k, ∑ i, b i * v i k = 0) ∧
      ∑ i, a i * b i * a i = 1 := by
  classical
  obtain ⟨s, -, hs, vs⟩ := basis_subset v univ
  obtain ⟨t, ht, ht', vt⟩ := basis_subset v (univ \ s)
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show (s ∪ t).card < (univ : Finset ι).card by
      rw [card_univ]; have := card_union_le s t; omega)
  rw [mem_union, not_or] at hj'
  obtain ⟨a, ha, ha', ha''⟩ := weights v s j hj'.1 (vs j hj)
  obtain ⟨b, hb, hb', hb''⟩ := weights v t j hj'.2 (vt j (mem_sdiff.mpr ⟨hj, hj'.1⟩))
  refine ⟨a, b, ha'', hb'', ?_⟩
  rw [sum_eq_single_of_mem j hj, ha, hb, one_mul, one_mul]
  intro i _ hne
  by_cases hi : i ∈ s
  · rw [hb' i hne (fun h' => (mem_sdiff.mp (ht h')).2 hi), mul_zero, zero_mul]
  · rw [ha' i hne hi, zero_mul, zero_mul]

private lemma multinomial (K : Type) [Field K] (m : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (c : T → K) (a b d : T → ℕ),
      (∀ t, a t + b t + d t ≤ m) ∧
      ∀ x y z : K, (x + z - (y + y)) ^ m = ∑ t, c t * x ^ a t * y ^ b t * z ^ d t := by
  induction m with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0,
      by simp, by simp⟩
  | succ m ih =>
    obtain ⟨T, inst, c, a, b, d, deg, exp⟩ := ih
    refine ⟨T ⊕ (T ⊕ T), inferInstance,
      Sum.elim c (Sum.elim (fun t => -(c t + c t)) c),
      Sum.elim (fun t => a t + 1) (Sum.elim a a),
      Sum.elim b (Sum.elim (fun t => b t + 1) b),
      Sum.elim d (Sum.elim d (fun t => d t + 1)), ?_, ?_⟩
    · rintro (t | t | t) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
        have := deg t <;> omega
    · intro x y z
      rw [pow_succ, exp, sum_mul, Fintype.sum_sum_type, Fintype.sum_sum_type,
        ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [Sum.elim_inl, Sum.elim_inr, pow_succ]
      ring


variable {p n : ℕ}

private lemma step (K : Type) [Field K] (hp : 0 < p) :
    ∃ (T : Type) (_ : Fintype T) (c : T → K) (a b d : T → Fin p),
      (∀ t, (a t).val + (b t).val + (d t).val ≤ p - 1) ∧ ∀ x y z : K,
      1 - (x + z - (y + y)) ^ (p - 1) =
      ∑ t, c t * x ^ (a t).val * y ^ (b t).val * z ^ (d t).val := by
  obtain ⟨T, inst, c, a, b, d, deg, exp⟩ := multinomial K (p - 1)
  refine ⟨Option T, inferInstance, (Option.elim · 1 (-c)),
    (fun t => ⟨t.elim 0 a, ?_⟩), (fun t => ⟨t.elim 0 b, ?_⟩),
    (fun t => ⟨t.elim 0 d, ?_⟩), ?_, ?_⟩
  · cases t with
    | none => exact hp
    | some i => simp only [Option.elim_some]; have := deg i; omega
  · cases t with
    | none => exact hp
    | some i => simp only [Option.elim_some]; have := deg i; omega
  · cases t with
    | none => exact hp
    | some i => simp only [Option.elim_some]; have := deg i; omega
  · rintro (_ | i)
    · exact Nat.zero_le _
    · exact deg i
  · intro x y z
    simp [Fintype.sum_option, exp, ← sub_eq_add_neg]

abbrev Small (p n : ℕ) :=
  {f : Fin n → Fin p // 3 * (∑ i, (f i).val) ≤ n * (p - 1)}

private def monomial (w : Fin n → K) (f : Fin n → Fin p) : K := ∏ t, w t ^ (f t).val

private lemma contraction (a b u v s : ι → K) (c : K) :
    (∑ t : ι × ι × ι, a t.1 * b t.2.1 * a t.2.2 *
      (c * u t.1 * v t.2.1 * s t.2.2)) =
    c * (∑ i, a i * u i) * (∑ j, b j * v j) * (∑ k, a k * s k) := by
  simp only [Fintype.sum_prod_type, mul_assoc]
  simp only [sum_mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

variable [Fact p.Prime] {w : ι → Fin n → ZMod p}

omit [Fintype ι] in
private lemma tensor (hw : IsCode (P p) w) (i j k : ι) [DecidableEq ι] :
    ∏ t, (1 - (w i t + w k t - (w j t + w j t)) ^ (p - 1)) =
      if i = j ∧ j = k then 1 else 0 := by
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      simp [ZMod.pow_card_sub_one]
  · next h =>
      obtain ⟨t, ht⟩ := not_forall.mp (mt (hw i j k) h)
      apply prod_eq_zero (mem_univ t)
      rw [ZMod.pow_card_sub_one, ite_eq_left (sub_ne_zero.mpr ht), sub_self]

theorem small_bound (hw : IsCode (P p) w) :
    Fintype.card ι ≤ 2 * Fintype.card (Small p n) := by
  classical
  by_contra! h
  obtain ⟨u, v, hu, hv, hdiag⟩ :=
    annihilators (fun i (f : Small p n) => monomial (w i) f.val) h
  obtain ⟨T, inst, c, a, b, d, deg, exp⟩ := step (ZMod p) (Fact.out : p.Prime).pos
  have eq : (∑ r : ι × ι × ι, u r.1 * v r.2.1 * u r.2.2 *
      ∏ t, (1 - (w r.1 t + w r.2.2 t - (w r.2.1 t + w r.2.1 t)) ^ (p - 1))) = 1 := by
    simpa [Fintype.sum_prod_type, tensor hw, ite_and] using hdiag
  apply zero_ne_one (α := ZMod p)
  rw [← eq]
  symm
  simp only [exp, Fintype.prod_sum, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro g _
  have hg := sum_le_sum (s := univ) (fun i _ => deg (g i))
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hg
  have hc : 3 * (∑ t, (a (g t)).val) ≤ n * (p - 1) ∨
      3 * (∑ t, (b (g t)).val) ≤ n * (p - 1) ∨
      3 * (∑ t, (d (g t)).val) ≤ n * (p - 1) := by omega
  refine (contraction u v (fun i => monomial (w i) (a ∘ g))
    (fun i => monomial (w i) (b ∘ g)) (fun i => monomial (w i) (d ∘ g)) (∏ t, c (g t))).trans ?_
  rcases hc with ha | hb | hd
  · rw [hu ⟨a ∘ g, ha⟩, mul_zero, zero_mul, zero_mul]
  · rw [hv ⟨b ∘ g, hb⟩, mul_zero, zero_mul]
  · rw [hu ⟨d ∘ g, hd⟩, mul_zero]

open Real

omit [Fact p.Prime] in
private lemma count (hp : 1 < p) {z : ℝ} (hz : 0 < z) :
    (Fintype.card (Small p n) : ℝ) ≤
      (exp z * ∑ i : Fin p, exp (-3 * z / (p - 1 : ℝ)) ^ i.val) ^ n := by
  let u := -3 * z / (p - 1 : ℝ)
  let W := fun f : Fin n → Fin p => exp z ^ n * ∏ t, exp u ^ (f t).val
  have h₁ (f : Small p n) : 1 ≤ W f.val := by
    have hp' : (0 : ℝ) < p - 1 := by exact sub_pos.mpr (by exact_mod_cast hp)
    have h : 3 * (∑ i, ((f.val i).val : ℝ)) ≤ (n : ℝ) * (p - 1) := by
      have he := Nat.cast_le (α := ℝ) |>.mpr f.property
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sub hp.le,
        Nat.cast_one] using he
    simp only [W, ← exp_nat_mul, ← exp_sum, ← exp_add, one_le_exp_iff, ← sum_mul]
    dsimp [u]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hz.le]
  calc
    _ = ∑ _i : Small p n, (1 : ℝ) := by simp
    _ ≤ ∑ i : Small p n, W i.val := sum_le_sum fun i _ => h₁ i
    _ ≤ ∑ i, W i := by
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun f : Fin n → Fin p => 3 * ∑ t, (f t).val ≤ n * (p - 1)) W]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold W; positivity)
    _ = _ := by
      have hs := Fintype.prod_sum (fun (_ : Fin n) (i : Fin p) => exp u ^ i.val)
      simp only [prod_const, card_univ, Fintype.card_fin] at hs
      rw [mul_pow, hs, mul_sum]

theorem capacity_bound {z : ℝ} (hz : 0 < z) :
    capacity (P p) ≤ exp z * ∑ i : Fin p, exp (-3 * z / (p - 1 : ℝ)) ^ i.val := by
  let x := exp z * ∑ i : Fin p, exp (-3 * z / (p - 1 : ℝ)) ^ i.val
  have hx : 0 < x := mul_pos (exp_pos _) (sum_pos
    (fun _ _ => pow_pos (exp_pos _) _) univ_nonempty)
  apply capacity_le hx.le
  intro n _ ι _ w hw
  by_contra! hh
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div (pow_pos hx n)).mpr hh)
  obtain ⟨v, hv⟩ := hw.concatenate (le_refl (q * n))
  have hc : (Fintype.card (Fin q → ι) : ℝ) ≤ 2 * x ^ (q * n) := calc
    _ ≤ 2 * (Fintype.card (Small p (q * n)) : ℝ) := by exact_mod_cast small_bound hv
    _ ≤ _ := mul_le_mul_of_nonneg_left (count (Fact.out : p.Prime).one_lt hz) (by norm_num)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm q, pow_mul] at hc
  rw [div_pow, lt_div_iff₀ (by positivity)] at hq
  exact hq.not_ge hc

end Shannon.PolynomialBound
