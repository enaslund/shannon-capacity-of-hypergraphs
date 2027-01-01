module

public import Shannon.WeightedGrowth

@[expose] public section

/-!
# Lifting a code from a quotient

A quotient letter names a block in the parent alphabet. Each word of a
quotient code selects a product of blocks. We can use a separate inner
code on each product. If three resulting words form a weak triple,
their labels must agree by the outer code, then the words themselves
agree by the inner code. This works even when blocks overlap.

To add the contributions of different products, first realize any rate
below capacity at all lengths up to a constant factor (`all_lengths`).
The constant disappears on taking roots (`Components.lower`).
-/

namespace Shannon.Tensor

open Slopes Finset Real

variable {ι β : Type} [DecidableEq ι] [Fintype ι] {X : ι → Weighted}
  {u v : ι → ℕ} {m : ℕ}

omit [DecidableEq ι] in
theorem positive_code (hX : Positive X) (v : ι → ℕ) :
    ∃ C : Code X v, 0 < C.mass := by
  choose a ha using hX
  let C : Code X v :=
    { Index := Unit
      word := fun _ i _ => a i
      independent := fun _ _ _ _ => ⟨rfl, rfl⟩ }
  refine ⟨C, ?_⟩
  simp only [Code.mass, C, Fintype.sum_unique, weight]
  exact prod_pos fun i _ => prod_pos fun _ _ => by exact_mod_cast ha i

omit [DecidableEq ι] in
theorem rate_witness (hX : Positive X) (u : ι → ℕ) {b : ℝ}
    (hb : 0 < b) (h : b < (2 : ℝ) ^ F X u) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : Code X (n • u), b ^ n < C.mass := by
  have hl := logb_lt_logb (by norm_num : (1 : ℝ) < 2) hb h
  rw [logb_rpow (by norm_num) (by norm_num)] at hl
  obtain ⟨_, ⟨n, hn, C, hC, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (rates_nonempty hX u) hl
  refine ⟨n, hn, C, ?_⟩
  by_contra! h'
  have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hC h'
  rw [logb_pow] at hlog
  rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ))] at hlt
  linarith

omit [DecidableEq ι] in
/-- A single constant suffices for every length, including length zero. -/
theorem all_lengths (hX : Positive X) (u : ι → ℕ) {b : ℝ}
    (hb : 0 < b) (h : b < (2 : ℝ) ^ F X u) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ C : Code X (n • u), c * b ^ n ≤ C.mass := by
  obtain ⟨k, hk, D, hD⟩ := rate_witness hX u hb h
  choose R hR using fun n : ℕ => positive_code hX (n • u)
  let f := fun n : ℕ => (R n).mass / b ^ n
  obtain ⟨j, _, hj⟩ := exists_min_image (range k) f (nonempty_range_iff.mpr hk.ne')
  refine ⟨f j, div_pos (hR j) (pow_pos hb _), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < k
    · exact ⟨R n, (le_div_iff₀ (pow_pos hb n)).mp (hj n (mem_range.mpr hn))⟩
    obtain ⟨B, hB⟩ := ih (n - k) (by omega)
    have hk' : n - k + k = n := by omega
    have hx : ∃ C : Code X ((n - k + k) • u), f j * b ^ (n - k + k) ≤ C.mass := by
      rw [add_nsmul]
      refine ⟨B.join D, ?_⟩
      rw [pow_add, ← mul_assoc, Code.mass_join]
      exact mul_le_mul hB hD.le (pow_nonneg hb.le _) B.mass_nonneg
    rwa [hk'] at hx

omit [DecidableEq ι] in
theorem join_many [Fintype β] (V : β → ι → ℕ) (C : ∀ i, Code X (V i)) :
    ∃ D : Code X (∑ i, V i), D.mass = ∏ i, (C i).mass := by
  classical
  induction (univ : Finset β) using Finset.induction_on with
  | empty =>
    rw [sum_empty, prod_empty]
    let R : Code X (0 : ι → ℕ) :=
      { Index := Unit
        word := fun _ _ j => Fin.elim0 j
        independent := fun _ _ _ _ => ⟨rfl, rfl⟩ }
    exact ⟨R, by simp [R, Code.mass, weight]⟩
  | @insert i s hi ih =>
    obtain ⟨D, hD⟩ := ih
    rw [sum_insert hi, prod_insert hi]
    exact ⟨(C i).join D, by rw [Code.mass_join, hD]⟩

/-- A family of inclusions with no mixed weak triples. Each component
has a fixed scalar factor, for instance the weight of an outer word. -/
structure Components (X : ι → Weighted) (V : β → ι → ℕ) (v : ι → ℕ) (a : β → ℝ) where
  map : ∀ i, Word X (V i) → Word X v
  projects : ∀ i j k x y z, weak (map i x) (map j y) (map k z) → i = j ∧ j = k
  within : ∀ i x y z, weak (map i x) (map i y) (map i z) → weak x y z
  weights : ∀ i x, weight X (map i x) = a i * weight X x

namespace Components
variable {V : β → ι → ℕ} {a : β → ℝ} (B : Components X V v a)

def combine [Fintype β] (C : ∀ i, Code X (V i)) : Code X v where
  Index := (i : β) × (C i).Index
  word r := B.map r.1 ((C r.1).word r.2)
  independent := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ h
    obtain ⟨rfl, rfl⟩ := B.projects i j k _ _ _ h
    obtain ⟨rfl, rfl⟩ := (C i).independent x y z (B.within _ _ _ _ h)
    exact ⟨rfl, rfl⟩

omit [DecidableEq ι] in
theorem combine_mass [Fintype β] (C : ∀ i, Code X (V i)) :
    (B.combine C).mass = ∑ i, a i * (C i).mass := by
  unfold Code.mass
  change (∑ r : (i : β) × (C i).Index, weight X ((B.combine C).word r)) = _
  rw [Fintype.sum_sigma]
  simp [combine, B.weights, mul_sum]

include B in
omit [DecidableEq ι] in
theorem power (n : ℕ) : Nonempty (Components X
    (fun σ : Fin n → β => ∑ j, V (σ j)) (n • v) (fun σ => ∏ j, a (σ j))) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty, zero_smul, prod_empty]
    refine ⟨fun _ x => x, ?_, fun _ _ _ _ h => h, ?_⟩
    · exact fun _ _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · simp
  | succ n ih =>
    obtain ⟨T⟩ := ih
    simp_rw [succ_nsmul', Fin.sum_univ_succ, Fin.prod_univ_succ]
    let tail := fun (σ : Fin (n + 1) → β) j => σ (Fin.succ j)
    refine ⟨fun σ x => append (B.map (σ 0) (left x)) (T.map (tail σ) (right x)), ?_, ?_, ?_⟩
    · intro σ τ ω x y z h
      rw [weak_iff] at h
      simp only [left_append, right_append] at h
      have h0 := B.projects _ _ _ _ _ _ h.1
      have h1 := T.projects _ _ _ _ _ _ h.2
      exact ⟨funext (Fin.cases h0.1 (fun i => congrFun h1.1 i)),
        funext (Fin.cases h0.2 (fun i => congrFun h1.2 i))⟩
    · intro σ x y z h
      rw [weak_iff] at h ⊢
      simp only [left_append, right_append] at h
      exact ⟨B.within _ _ _ _ h.1, T.within _ _ _ _ h.2⟩
    · intro σ x
      rw [weight_append, B.weights, T.weights, weight_split x]
      unfold left right tail
      ring

variable [Fintype β]

omit [DecidableEq ι] in
/-- For each fixed component string group equal symbols, choose the
corresponding codes, and multiply their weights. -/
theorem string_mass (V : β → ι → ℕ) (b c : β → ℝ)
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (H : ∀ i (n : ℕ), ∃ C : Code X (n • V i), c i * b i ^ n ≤ C.mass)
    (σ : Fin m → β) :
    ∃ R : Code X (∑ j, V (σ j)), (∏ i, c i) * (∏ j, b (σ j)) ≤ R.mass := by
  classical
  let n := fun i => Fintype.card {j // σ j = i}
  have hsum : (∑ j, V (σ j)) = ∑ i, n i • V i := by
    rw [← Fintype.sum_fiberwise' σ V]
    simp [n]
  rw [hsum, ← Fintype.prod_fiberwise' σ b]
  simp only [prod_const, card_univ]
  choose C hC using fun i => H i (n i)
  obtain ⟨D, hD⟩ := join_many (fun i => n i • V i) C
  refine ⟨D, ?_⟩
  rw [hD, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (hc i).le (pow_nonneg (hb i).le _))
    (fun i _ => hC i)

include B in
omit [DecidableEq ι] in
theorem lower_rates (hX : Positive X) (ha : ∀ i, 0 ≤ a i) (b : β → ℝ)
    (hb : ∀ i, 0 < b i) (h : ∀ i, b i < (2 : ℝ) ^ F X (V i)) :
    ∑ i, a i * b i ≤ (2 : ℝ) ^ F X v := by
  classical
  choose c hc H using fun i => all_lengths hX (V i) (hb i) (h i)
  have hp (n : ℕ) (hn : 0 < n) : (∏ i, c i) * (∑ i, a i * b i) ^ n ≤ ((2 : ℝ) ^ F X v) ^ n := by
    obtain ⟨T⟩ := B.power n
    choose C hC using fun σ : Fin n → β => string_mass V b c hb hc H σ
    have hbound := mass_bound hn (T.combine C)
    rw [mul_comm (n : ℝ), rpow_mul_natCast (by norm_num), T.combine_mass] at hbound
    refine le_trans ?_ hbound
    have he : (∑ i, a i * b i) ^ n = ∑ σ : Fin n → β, ∏ j, a (σ j) * b (σ j) := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) i => a i * b i)]
      simp
    rw [he, mul_sum]
    apply sum_le_sum
    intro σ _
    rw [prod_mul_distrib, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC σ) (prod_nonneg fun _ _ => ha _)
  by_contra! hlt
  have hr : 0 < (2 : ℝ) ^ F X v := by positivity
  have hs := hr.trans hlt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (prod_pos (s := univ) (fun i _ => hc i))
    (show (2 : ℝ) ^ F X v / (∑ i, a i * b i) < 1 from (div_lt_one hs).mpr hlt)
  have hdiv : 0 ≤ (2 : ℝ) ^ F X v / (∑ i, a i * b i) := (div_pos hr hs).le
  have hlt' := lt_of_le_of_lt
    (pow_le_pow_of_le_one hdiv (show (2 : ℝ) ^ F X v / (∑ i, a i * b i) ≤ 1 from
      (div_le_one hs).mpr hlt.le) (Nat.le_succ n)) hn
  rw [div_pow, div_lt_iff₀ (pow_pos hs _)] at hlt'
  exact hlt'.not_ge (hp (n + 1) (Nat.succ_pos n))

include B in
omit [DecidableEq ι] in
theorem lower (hX : Positive X) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i * ((2 : ℝ) ^ F X (V i)) ≤ (2 : ℝ) ^ F X v := by
  by_contra! h
  let s := ∑ i, a i * ((2 : ℝ) ^ F X (V i))
  have hs : 0 < s := (by positivity : (0 : ℝ) < 2 ^ F X v).trans h
  obtain ⟨t, ht, ht'⟩ := exists_between ((div_lt_one hs).mpr h)
  have ht0 : 0 < t := (div_pos (by positivity) hs).trans ht
  have h' := B.lower_rates hX ha (fun i => 2 ^ F X (V i) * t)
    (fun _ => by positivity) (fun _ => mul_lt_of_lt_one_right (by positivity) ht')
  simp only [← mul_assoc, ← sum_mul] at h'
  exact (div_lt_iff₀ hs).mp ht |>.not_ge (by rwa [mul_comm])

end Components

/-- A weighted quotient with explicit maps from the blocks to the parent.
Each assignment of labels must work, including at any shared vertex. -/
structure Projection (P Q : Weighted) (B : Q.Letter → Weighted) where
  map : ∀ i, (B i).Letter → P.Letter
  projects : ∀ i j k x y z, P.H (map i x) (map j y) (map k z) → Q.H i j k
  within : ∀ i x y z, P.H (map i x) (map i y) (map i z) → (B i).H x y z
  weights : ∀ i x, P.mass (map i x) = (B i).mass x

/-- A projection in a finite family of weighted alphabets. -/
abbrev Blocks (X : ι → Weighted) (P Q : ι) (B : (X Q).Letter → ι) :=
  Projection (X P) (X Q) (fun i => X (B i))

namespace Blocks

variable {P Q : ι} {B : (X Q).Letter → ι} (D : Blocks X P Q B)

/-- The heterogeneous tensor of the blocks selected by a string of labels. -/
structure Stack (X : ι → Weighted) (P Q : ι) (B : (X Q).Letter → ι) (n : ℕ) where
  map : ∀ σ : Fin n → (X Q).Letter, Word X (∑ c, e (B (σ c))) → Fin n → (X P).Letter
  projects : ∀ σ τ ω x y z,
    (∀ c, (X P).H (map σ x c) (map τ y c) (map ω z c)) → ∀ c, (X Q).H (σ c) (τ c) (ω c)
  within : ∀ σ x y z, (∀ c, (X P).H (map σ x c) (map σ y c) (map σ z c)) → weak x y z
  weights : ∀ σ x, (∏ c, ((X P).mass (map σ x c) : ℝ)) = weight X x

include D in
theorem stack (n : ℕ) : Nonempty (Stack X P Q B n) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ c => Fin.elim0 c, fun _ _ _ _ _ _ _ c => Fin.elim0 c, ?_, ?_⟩
    · intro σ x y z _ i c
      have h := c.isLt
      simp at h
    · intro σ x
      simp [weight]
  | succ n ih =>
    obtain ⟨T⟩ := ih
    let tail := fun (σ : Fin (n + 1) → (X Q).Letter) j => σ (Fin.succ j)
    have he (σ : Fin (n + 1) → (X Q).Letter) :
        ∑ c, e (B (σ c)) = (1 : ℕ) • e (B (σ 0)) + ∑ c, e (B (tail σ c)) := by
      rw [Fin.sum_univ_succ, one_smul]
    let split := fun (σ : Fin (n + 1) → (X Q).Letter)
        (x : Word X (∑ c, e (B (σ c)))) =>
      Eq.mp (congrArg (Word X) (he σ)) x
    let head := fun σ x => unpack (left (split σ x)) 0
    refine ⟨fun σ x => Fin.cons (D.map (σ 0) (head σ x)) (T.map (tail σ) (right (split σ x))),
      ?_, ?_, ?_⟩
    · intro σ τ ω x y z h
      refine Fin.cases ?_ ?_
      · apply D.projects
        simpa using h 0
      · apply T.projects (tail σ) (tail τ) (tail ω)
          (right (split σ x)) (right (split τ y)) (right (split ω z))
        intro c
        simpa using h c.succ
    · intro σ x y z h
      have h0 : (X P).H (D.map (σ 0) (head σ x)) (D.map (σ 0) (head σ y))
          (D.map (σ 0) (head σ z)) := by simpa using h 0
      have hh : weak (split σ x) (split σ y) (split σ z) := by
        rw [weak_iff, weak_unpack]
        refine ⟨?_, T.within _ _ _ _ (fun c => ?_)⟩
        · intro c
          rw [Subsingleton.elim c (0 : Fin 1)]
          exact D.within _ _ _ _ h0
        · simpa using h c.succ
      have eq {u v : ι → ℕ} (h : u = v) (x y z : Word X u) :
          weak (Eq.mp (congrArg (Word X) h) x) (Eq.mp (congrArg (Word X) h) y)
            (Eq.mp (congrArg (Word X) h) z) → weak x y z := by
        subst v
        exact id
      exact eq (he σ) x y z hh
    · intro σ x
      have eq {u v : ι → ℕ} (h : u = v) (x : Word X u) :
          weight X x = weight X (Eq.mp (congrArg (Word X) h) x) := by
        subst v
        rfl
      rw [eq (he σ) x, Fin.prod_univ_succ]
      change _ = weight X (split σ x)
      rw [weight_split]
      change _ = weight X (left (split σ x)) * weight X (right (split σ x))
      rw [weight_unpack]
      simp [T.weights, D.weights, head]

variable (C : Code X (v + m • e Q))

def labels (r : C.Index) := unpack (right (C.word r))

/-- The components corresponding to the outer code are disjoint, even
if some of the single-letter blocks overlap. -/
noncomputable def components (T : Stack X P Q B m) :
    Components X (fun r => v + ∑ j, e (B (labels C r j))) (v + (v + m • e P))
      (fun r => weight X (left (C.word r))) where
  map i x := append (left (C.word i)) (append (left x) (pack (T.map (labels C i) (right x))))
  projects i j k x y z h := by
    apply C.independent
    change weak (C.word i) (C.word j) (C.word k)
    rw [weak_iff, weak_unpack]
    rw [weak_iff] at h
    simp only [left_append, right_append] at h
    have hb := (weak_iff _ _ _).mp h.2
    simp only [right_append, weak_unpack, unpack_pack] at hb
    exact ⟨h.1, T.projects _ _ _ _ _ _ hb.2⟩
  within i x y z h := by
    have hb := ((weak_iff _ _ _).mp h).2
    simp only [right_append] at hb
    rw [weak_iff] at hb ⊢
    simp only [left_append, right_append, weak_unpack, unpack_pack] at hb
    exact ⟨hb.1, T.within _ _ _ _ hb.2⟩
  weights i x := by
    rw [weight_append, weight_append, weight_unpack (pack _), unpack_pack, T.weights]
    exact congrArg (fun t => weight X (left (C.word i)) * t) (weight_split x).symm

include D in
theorem components_bound (hX : Positive X) :
    ∑ r, weight X (left (C.word r)) *
      ((2 : ℝ) ^ F X (v + ∑ j, e (B (labels C r j)))) ≤
      (2 : ℝ) ^ F X (v + (v + m • e P)) := by
  obtain ⟨T⟩ := D.stack m
  exact (components C T).lower hX (fun _ => weight_nonneg _)

include D in
/-- A codeword's relative gain can be bounded uniformly over all choices
of labels, allowing the lower bound to be summed over the code. -/
theorem lift_code (hX : Positive X) (w : (X Q).Letter → ℝ)
    (hw : ∀ i, ((X Q).mass i : ℝ) ≤ 2 ^ w i) (c : ℝ)
    (price : ∀ σ : Fin m → (X Q).Letter, c + ∑ j, w (σ j) ≤
      F X (v + ∑ j, e (B (σ j)))) :
    C.mass * (2 : ℝ) ^ c ≤ (2 : ℝ) ^ F X (v + (v + m • e P)) := by
  unfold Code.mass
  rw [sum_mul]
  apply le_trans _ (D.components_bound C hX)
  apply sum_le_sum
  intro r _
  have hw' : weight X (right (C.word r)) ≤ (2 : ℝ) ^ (∑ j, w (labels C r j)) := by
    rw [weight_unpack]
    refine le_trans (prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => hw (labels C r i))) ?_
    apply le_of_eq
    induction (univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi, ih, rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hs := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (price (labels C r))
  rw [rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm] at hs
  rw [weight_split, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hw' (by positivity)).trans hs) (weight_nonneg _)

include D in
theorem lift (hX : Positive X) (w : (X Q).Letter → ℝ)
    (hw : ∀ i, ((X Q).mass i : ℝ) ≤ 2 ^ w i)
    (z : ι → ℕ) (c : ℝ)
    (price : ∀ (n : ℕ) (σ : Fin n → (X Q).Letter),
      n * (F X z + c) + ∑ j, w (σ j) ≤ F X (n • z + ∑ j, e (B (σ j)))) :
    F X (z + e Q) + F X z + c ≤ F X (2 • z + e P) := by
  rw [add_assoc, ← le_sub_iff_add_le]
  apply F_le hX
  intro n hn
  rw [smul_add]
  intro A hA
  have h := D.lift_code A hX w hw (n * (F X z + c)) (price n)
  have he : n • z + (n • z + n • e P) = n • (2 • z + e P) := by
    rw [two_smul, smul_add, smul_add, add_assoc]
  rw [he, F_power hX] at h
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos hA (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) h
  rw [logb_mul hA.ne' (by positivity), logb_rpow (by norm_num) (by norm_num),
    logb_rpow (by norm_num) (by norm_num)] at hl
  linarith

include D in
/-- A scaled form convenient for compactness. The conclusion is a closed
constraint even when some of the limiting block values vanish. -/
theorem quotient_scaled (hX : Positive X) {t : ι} (A : (growth X hX).Limit t)
    (r : ℝ) (hr : 0 < r) (hw : ∀ i, r * ((X Q).mass i : ℝ) ≤ A.value (B i)) :
    r * A.value Q ≤ A.value P := by
  let w := fun i => A.L (B i) - logb 2 r
  have hw' (i : (X Q).Letter) : ((X Q).mass i : ℝ) ≤ 2 ^ w i := by
    unfold w
    rw [rpow_sub (by norm_num : (0 : ℝ) < 2), rpow_logb (by norm_num) (by norm_num) hr]
    exact (le_div_iff₀' hr).mpr (hw i)
  have h := A.quotient P Q B w (D.lift hX w hw') (logb 2 r) (fun i => by simp [w])
  have hl := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_logb (by norm_num) (by norm_num) hr,
    mul_comm] at hl
  exact hl

end Blocks

end Shannon.Tensor
