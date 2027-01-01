module

public import Shannon.LayerQuotient
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Ordered sums for a directed relation

If a triple has its midpoint in the first block, both endpoints must
be there too. On the two block labels, every layer of constant Hamming
weight is a code. Thus their values add, even with arbitrary weights.
-/

@[expose] public section
noncomputable section
namespace Shannon.F11
open Tensor Layer

variable {T : Graph} (V : Global T)

private def early : Model (Fin 2) :=
  ⟨fun x y z => y = 0 → x = 0 ∧ z = 0, fun _ h => ⟨h,h⟩⟩

private def zeros {n : ℕ} (w : Fin n → Fin 2) := Finset.univ.filter (fun t => w t = 0)

private def wt {n : ℕ} (w : Fin n → Fin 2) : Fin (n+1) :=
  ⟨(zeros w).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (zeros w))⟩

private lemma layer_code {n : ℕ} (d : Fin (n+1)) :
    IsCode early.H (fun w : {w : Fin n → Fin 2 // wt w = d} => w.val) := by
  have aux (x y : {w : Fin n → Fin 2 // wt w = d})
      (h : ∀ t, x.val t = 0 → y.val t = 0) : x = y := by
    have he : zeros x.val = zeros y.val :=
      Finset.eq_of_subset_of_card_le
        (by intro t; simp [zeros]; exact h t)
        (congrArg Fin.val (y.property.trans x.property.symm)).le
    apply Subtype.ext
    funext t
    have hiff : x.val t = 0 ↔ y.val t = 0 := by
      simpa [zeros] using (Finset.ext_iff.mp he t)
    exact (show ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b by decide) _ _ hiff
  exact fun x y z h => ⟨(aux y x fun t ht => (h t ht).1).symm, aux y z fun t ht => (h t ht).2⟩

private lemma early_price {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i) ≤ early.price V w := by
  by_contra! h
  have hs := (early.nonneg V w).trans_lt h
  have ex : ∃ i, 0 < w i := by
    by_contra! he
    exact hs.not_ge (Finset.sum_nonpos (fun i _ => he i))
  obtain ⟨i, hi⟩ := ex
  let g := early.graph w ⟨i, hi⟩
  rw [early.eq V ⟨i,hi⟩] at h
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (div_nonneg (V.pos g).le hs.le) ((div_lt_one hs).mpr h)
  obtain ⟨n, hn, he⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    (lim.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  have bound (d : Fin (n+1)) :
      ∑ x : {x : Fin n → Fin 2 // wt x = d}, ∏ t, w (x.val t) ≤ V.val g ^ n := by
    simpa only [g, Model.graph, Real.coe_toNNReal _ (hw _)] using
      V.code_bound g hn _ (layer_code d)
  have le : (∑ i, w i) ^ n ≤ (n+1 : ℝ) * V.val g ^ n := by
    rw [← show ∏ _ : Fin n, ∑ i, w i = (∑ i, w i) ^ n by simp,
      Fintype.prod_sum, ← Fintype.sum_fiberwise wt]
    exact (Finset.sum_le_sum (fun d _ => bound d)).trans_eq (by simp)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_one, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hs _)] at he
  linarith only [he, le, mul_le_mul_of_nonneg_right hn' (pow_pos (V.pos g) n).le]

variable {α : Type} (G : Model α)

/-- Value of the induced relation with unit masses. -/
def value (s : Finset α) := cost V G (fun _ => 1) s

lemma value_nonneg (s : Finset α) : 0 ≤ value V G s := cost_nonneg _ _ _ _

lemma value_mono {s t : Finset α} (h : s ⊆ t) : value V G s ≤ value V G t :=
  cost_mono _ _ _ h

@[simp] lemma value_single (i : α) : value V G {i} = 1 := by
  refine le_antisymm ((Model.upper _ _ (w := fun _ : (↑({i} : Finset α) : Type) => (1:ℝ))
    (by simp)).trans ?_) ((block G {i}).lower V (fun _ => 1) ⟨i, by simp⟩)
  simp

lemma value_union [DecidableEq α] (s t : Finset α)
    (h : ∀ x ∈ s ∪ t, ∀ y ∈ s, ∀ z ∈ t, ¬G.H x y z)
    (symm : ∀ x y z, G.H x y z → G.H z y x) :
    value V G s + value V G t ≤ value V G (s ∪ t) := by
  let u := ![s, t]
  have sub (i : Fin 2) : u i ⊆ s ∪ t := by fin_cases i <;> simp [u]
  let w (i) := value V G (u i)
  have e : value V G s + value V G t = ∑ i, w i := (Fin.sum_univ_two w).symm
  rw [e]
  refine (early_price V (fun _ => value_nonneg _ _ _)).trans
    (quotient V G (fun _ => 1) early _ u w (by simp) sub ?_ (fun _ => le_rfl))
  rintro a b c x y z hx hy hz hp rfl
  constructor
  · fin_cases a
    · rfl
    · exact (h z (sub c hz) y hy x hx (symm _ _ _ hp)).elim
  · fin_cases c
    · rfl
    · exact (h x (sub a hx) y hy z hz hp).elim

/-- A map that pulls triples back can only increase value. -/
lemma value_map {β : Type} (H : Model β) {s : Finset α} {t : Finset β} (f : α → β)
    (mem : ∀ i ∈ s, f i ∈ t)
    (read : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, H.H (f i) (f j) (f k) → G.H i j k) :
    value V G s ≤ value V H t := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · exact ((block G ∅).upper V (w := fun _ => 1) (by simp)).trans
      (by simpa using value_nonneg V H t)
  unfold value cost
  rw [(block _ _).eq V ⟨⟨i,hi⟩,one_pos⟩,(block _ _).eq V ⟨⟨_,mem i hi⟩,one_pos⟩]
  exact V.transport _ _ ⟨fun x => ⟨f x.val,mem _ x.property⟩,
    fun x y z => read _ x.property _ y.property _ z.property, fun _ => rfl⟩

def times {β : Type} (H : Model β) : Model (α × β) :=
  ⟨fun i j k => G.H i.1 j.1 k.1 ∧ H.H i.2 j.2 k.2, fun _ => ⟨G.diag _,H.diag _⟩⟩

lemma value_prod {β : Type} (H : Model β) (s : Finset α) (t : Finset β) :
    value V (times G H) (s ×ˢ t) = value V G s * value V H t := by
  have empty {γ : Type} (M : Model γ) : value V M ∅ = 0 :=
    le_antisymm (((block M ∅).upper V (w := fun _ => 1) (by simp)).trans (by simp))
      (value_nonneg _ _ _)
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp [empty]
  rcases t.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · simp [empty]
  let X := (block G s).graph (fun _ => 1) ⟨⟨i,hi⟩,one_pos⟩
  let Y := (block H t).graph (fun _ => 1) ⟨⟨j,hj⟩,one_pos⟩
  unfold value cost
  rw [(block G s).eq V ⟨⟨i,hi⟩,one_pos⟩, (block H t).eq V ⟨⟨j,hj⟩,one_pos⟩,
    (block _ _).eq V ⟨⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩⟩,one_pos⟩,
    ← V.multiply X Y (Signed.product X Y) rfl]
  refine le_antisymm (V.transport _ _ ⟨fun i =>
      (⟨i.val.1, (Finset.mem_product.mp i.property).1⟩,
       ⟨i.val.2, (Finset.mem_product.mp i.property).2⟩), fun _ _ _ p => p, ?_⟩)
    (V.transport _ _ ⟨fun i => ⟨(i.1.val, i.2.val), Finset.mem_product.mpr
      ⟨i.1.property, i.2.property⟩⟩, fun _ _ _ p => p, ?_⟩)
  all_goals intro; simp [Signed.product,Weighted.prod,X,Y,Model.graph]

end Shannon.F11
