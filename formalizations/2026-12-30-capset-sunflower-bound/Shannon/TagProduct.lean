module

public import Shannon.OrderedTransfer
public import Shannon.ActiveExpectation

@[expose] public section

/-!
# Removing polynomial losses from a comparison of powers

We work with a finite alphabet, allowing a zero price on any subset.
-/

noncomputable section
namespace Shannon.Layer.Tags
open Tensor Target Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {ι β : Type} [Fintype ι] [Fintype β] {T : Graph} (V : Global T)
  {G : Model ι} {Q : Model β} {v : β → ℝ} {w : ι → ℝ}

lemma map_price (hw : ∀ i, 0 ≤ w i) (f : β → ι)
    (bound : ∀ i, v i ≤ w (f i))
    (proj : ∀ i j k, 0 < v i → 0 < v j → 0 < v k →
      G.H (f i) (f j) (f k) → Q.H i j k) :
    Q.price V v ≤ G.price V w := by
  rw [← cost_univ V G w]
  let t (i) := if 0 < v i then ({f i} : Finset ι) else ∅
  apply quotient V G w Q _ t v hw (fun _ => Finset.subset_univ _)
  · intro i j k x y z hx hy hz e
    have mem (i x) : x ∈ t i ↔ 0 < v i ∧ x = f i := by by_cases e : 0 < v i <;> simp [t,e]
    rw [mem] at hx hy hz
    exact proj i j k hx.1 hy.1 hz.1 (by rw [← hx.2,← hy.2,← hz.2]; exact e)
  intro i
  by_cases h : 0 < v i
  · rw [show t i = {f i} by simp [t,h],singleton_cost V G hw]
    exact bound i
  exact (not_lt.mp h).trans (cost_nonneg _ _ _ _)

def words (G : Model ι) (n : ℕ) : Model (Fin n → ι) :=
  ⟨fun x y z => ∀ i, G.H (x i) (y i) (z i), fun _ _ => G.diag _⟩

def weight (w : ι → ℝ) {n : ℕ} (x : Fin n → ι) := ∏ i, w (x i)

omit [Fintype ι] in
lemma pos (hw : ∀ i, 0 ≤ w i) {n} (x : Fin n → ι) : 0 ≤ weight w x :=
  Finset.prod_nonneg fun _ _ => hw _

lemma product_price (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    (times G Q).price V (tensor w v) = G.price V w * Q.price V v := by
  simpa only [Finset.univ_product_univ,cost_univ] using
    cost_times V G Q hw hv Finset.univ Finset.univ

lemma price_words (G : Model ι) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    (words G n).price V (weight w) = (G.price V w)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h : ∀ i : Fin 0 → ι, weight w i = 1 := by simp [weight]
    exact le_antisymm (by simpa [h] using (words G 0).upper V (pos hw))
      ((h Fin.elim0).ge.trans ((words G 0).lower V _ _))
  | succ n ih =>
    rw [pow_succ',← ih,← product_price V hw (pos hw)]
    have hh : ∀ x : Fin (n+1) → ι, weight w x =
        tensor w (weight w) (x 0, fun i : Fin n => x i.succ) := by
      intro x
      exact Fin.prod_univ_succ _
    refine le_antisymm
      (map_price V (fun x => mul_nonneg (hw x.1) (pos hw x.2))
        (fun x => (x 0,fun i : Fin n => x i.succ)) (fun x => (hh x).le) ?_)
      (map_price V (pos hw) (fun x => Fin.cons x.1 x.2) ?_ ?_)
    · intro i j k _ _ _ e l
      cases l using Fin.cases
      · exact e.1
      · exact e.2 _
    · intro i
      rw [hh,Fin.cons_zero]
      simp only [Fin.cons_succ]; exact le_rfl
    · intro i j k _ _ _ e
      exact ⟨by simpa using e 0, fun l => by simpa using e l.succ⟩

theorem remove_loss {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, x^n ≤ 4*(n+1:ℝ)*y^n) : x ≤ y := by
  by_cases he : y = 0
  · simpa [he] using h 1
  have p := hy.lt_of_ne (Ne.symm he)
  by_contra! e
  have a := (one_lt_div p).mpr e
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 a).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 a)
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0<1/4))).exists
  simp only [pow_one,pow_zero,← add_div,div_pow] at hn
  rw [div_div_eq_mul_div,div_lt_iff₀ (pow_pos (p.trans e) n)] at hn
  linarith only [hn,h n]

end Shannon.Layer.Tags
