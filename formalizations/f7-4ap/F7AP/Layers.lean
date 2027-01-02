module

public import F7AP.Price

/-!
# Adding prices by total score

For each label word, fill the positions of each label with a code in its
own block. All the fillings in a single score class form a code. There
are only linearly many classes, so the largest retains the full rate.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
open Space Finset
open scoped Classical

variable {α ι J : Type} [Space α] {A : Set α} {S : ι → Set α}

/-- Any weak quadruple choosing different blocks has a strict endpoint advantage. -/
def Scores (S : ι → Set α) (f : ι → ℕ) : Prop :=
  ∀ ⦃i j k l : ι⦄ ⦃a b c d : α⦄, a ∈ S i → b ∈ S j → c ∈ S k → d ∈ S l →
    weak a b c d → (i = j ∧ j = k ∧ k = l) ∨ f j + f k < f i + f l

variable [Fintype J] [Fintype ι]

/-- Fill each fiber independently. Only the product of the constant
prefactors is lost, regardless of the multiplicities. -/
private lemma fill (sub : ∀ i, S i ⊆ A) (u c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (hu : ∀ i, 0 ≤ u i)
    (get : ∀ i (I : Type) [Fintype I], ∃ D : Code (S i) I,
      c i * u i ^ Fintype.card I ≤ D.size) (w : J → ι) :
    ∃ C : Code A J, (∀ x j, C.word x j ∈ S (w j)) ∧
      (∏ i, c i) * ∏ j, u (w j) ≤ C.size := by
  choose D bound using fun i => get i {j // w j = i}
  let v (x : ∀ i, (D i).ι) (j : J) := (D (w j)).word (x (w j)) ⟨j, rfl⟩
  have mem x j : v x j ∈ S (w j) := (D _).mem _ _
  have read (x) (i) (t : {j // w j = i}) : v x t.val = (D i).word (x i) t := by
    rcases t with ⟨j, rfl⟩
    rfl
  refine ⟨⟨_, v, fun x j => sub _ (mem x j), ?_⟩, mem, ?_⟩
  · intro a b d e h
    have p i := (D i).free (a i) (b i) (d i) (e i) fun t => by
      simpa only [read _ i t] using h t.val
    exact ⟨funext fun i => (p i).1, funext fun i => (p i).2.1, funext fun i => (p i).2.2⟩
  · change _ ≤ (Fintype.card (∀ i, (D i).ι) : ℝ)
    rw [Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_fiberwise' w u, ← prod_mul_distrib]
    simp only [prod_const, card_univ]
    exact prod_le_prod₀ (fun i _ => mul_nonneg (hc i).le (pow_nonneg (hu i) _)) (fun i _ => bound i)

/-- One code for a whole layer of the score. -/
private lemma layer {f : ι → ℕ} (h : Scores S f)
    (C : (J → ι) → Code A J) (mem : ∀ w x j, (C w).word x j ∈ S (w j)) (r : ℕ) :
    ∃ D : Code A J, D.size = ∑ w : {w : J → ι // ∑ j, f (w j) = r}, (C w).size := by
  -- The index of a filling includes the label word itself.
  let W := {w : J → ι // ∑ j, f (w j) = r}
  let v (x : Σ w : W, (C w).ι) := (C x.1).word x.2
  refine ⟨⟨_, v, fun x j => (C x.1).mem _ _, ?_⟩, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨d, t⟩ p
    have test (j : J) := h (mem a x j) (mem b y j) (mem c z j) (mem d t j) (p j)
    have eq (j : J) : a.val j = b.val j ∧ b.val j = c.val j ∧ c.val j = d.val j := by
      refine (test j).resolve_right fun lt => ?_
      have le (i : J) (_ : i ∈ univ) :
          f (b.val i) + f (c.val i) ≤ f (a.val i) + f (d.val i) := by
        rcases test i with ⟨e, e', e''⟩ | g
        · rw [e, e', e'']
        exact g.le
      -- A strict advantage anywhere contradicts equality of the four total scores.
      have := sum_lt_sum le ⟨j, mem_univ _, lt⟩
      rw [sum_add_distrib, sum_add_distrib, a.property, b.property, c.property, d.property] at this
      exact lt_irrefl _ this
    have ab : a = b := Subtype.ext (funext fun j => (eq j).1)
    have bc : b = c := Subtype.ext (funext fun j => (eq j).2.1)
    have cd : c = d := Subtype.ext (funext fun j => (eq j).2.2)
    subst d c b
    obtain ⟨rfl, rfl, rfl⟩ := (C a).free x y z t p
    exact ⟨rfl, rfl, rfl⟩
  · change (Fintype.card (Σ w : W, (C w).ι) : ℝ) = _
    rw [Fintype.card_sigma, Nat.cast_sum]
    rfl

private lemma best {f : ι → ℕ} (h : Scores S f)
    (C : (J → ι) → Code A J) (mem : ∀ w x j, (C w).word x j ∈ S (w j)) :
    ∃ D : Code A J, ∑ w, (C w).size ≤
      (Fintype.card J * (↑(univ.sup f) : ℝ) + 1) * D.size := by
  let g (w : J → ι) := ∑ j, f (w j)
  let m := Fintype.card J * univ.sup f + 1
  have hg (w : J → ι) (_ : w ∈ univ) : g w ∈ range m := by
    rw [mem_range]
    apply Nat.lt_succ_of_le
    simpa using sum_le_card_nsmul univ (fun j => f (w j)) (univ.sup f)
      (fun j _ => le_sup (mem_univ (w j)))
  choose D size using layer h C mem
  obtain ⟨r, _, hr⟩ := exists_max_image (range m) (fun i => (D i).size) (by simp [m])
  refine ⟨D r, ?_⟩
  rw [← sum_fiberwise_of_maps_to hg (fun w => (C w).size)]
  have e (i : ℕ) : ∑ w ∈ univ.filter (fun w => g w = i), (C w).size = (D i).size := by
    rw [size, sum_subtype _ (by simp : ∀ w, w ∈ univ.filter (fun w => g w = i) ↔ g w = i)]
  simp_rw [e]
  simpa [m] using sum_le_card_nsmul (range m) (fun i => (D i).size) _ hr

/-- Absorb the linear number of layers by slightly decreasing the base. -/
private lemma loss {t u : ℝ} (ht : 0 < t) (hu : t < u) (s : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, (n * (s : ℝ) + 1) * k * t^n ≤ u^n := by
  have hp := sub_pos.mpr ((one_lt_div ht).mpr hu)
  let k := min 1 ((u / t - 1) / (s + 1 : ℝ))
  have hk : 0 < k := lt_min one_pos (by positivity)
  refine ⟨k, hk, fun n => ?_⟩
  have hs : s * k ≤ u / t - 1 := by
    have a := (le_div_iff₀ (by positivity : (0 : ℝ) < s + 1)).mp
      (min_le_right 1 ((u / t - 1) / (s + 1 : ℝ)))
    change k * _ ≤ _ at a
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ u / t - 1 by linarith) n
  rw [show 1 + (u / t - 1) = u / t by ring, div_pow, le_div_iff₀ (by positivity)] at hb
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht.le _)) hb
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),
    show k ≤ 1 from min_le_left _ _]

/-- Add the prices of blocks admitting a strictly separating score on their labels. -/
theorem Price.sum {f : ι → ℕ} {p : ι → ℝ} (sub : ∀ i, S i ⊆ A)
    (h : Scores S f) (price : ∀ i, Price (S i) (p i)) : Price A (∑ i, p i) := by
  have hp : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => (price i).nonneg
  refine ⟨hp, fun t ht ht' => ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_between ht'
  choose c hc get using fun i => (price i).get u (ht.trans hu) hu'
  obtain ⟨k, hk, b⟩ := loss ht hu (univ.sup f)
  have hc' := prod_pos (s := univ) (f := c) fun i _ => hc i
  refine ⟨k * ∏ i, c i, mul_pos hk hc', fun J _ => ?_⟩
  let v i := u * p i
  choose C mem bound using fill (J := J) sub v c hc
    (fun i => mul_nonneg (ht.trans hu).le (price i).nonneg) get
  obtain ⟨D, hD⟩ := best h C mem
  refine ⟨D, ?_⟩
  have sum := (sum_le_sum (fun w _ => bound w)).trans hD
  rw [← mul_sum, ← Fintype.prod_sum (fun (_ : J) (i : ι) => v i), prod_const, card_univ] at sum
  simp only [v, ← mul_sum, mul_pow] at sum
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card J * (↑(univ.sup f) : ℝ) + 1 by
    positivity)
  refine le_trans ?_ sum
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_right (b (Fintype.card J))
    (mul_nonneg hc'.le (pow_nonneg hp (Fintype.card J))) using 1 <;> ring

end Shannon.Seven
