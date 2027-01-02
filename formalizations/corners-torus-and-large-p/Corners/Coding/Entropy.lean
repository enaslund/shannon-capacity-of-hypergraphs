module

public import Corners.Coding.Conditional
public import Corners.Coding.Capacity

/-! # Entropy from the weighted word bound -/

@[expose] public section
noncomputable section
namespace Corners.Coding
open Finset Real

variable {I : Type}

def score (w v : Axis → I → ℝ) (i : I) := (∏ l, w l i * v l i)^(2/3:ℝ)

private lemma tangent {t M : ℝ} (ht : 0 ≤ t) (hM : 0 < M) {a b : Axis → ℝ}
    (ha : ∀ l, t ≤ a l) (hb : ∀ l, t ≤ b l) :
    -t * log t - (2/3)*((∑ l, -t * log (a l)) + ∑ l, -t * log (b l)) -
      t * log M + t ≤ (∏ l, a l * b l)^(2/3:ℝ) / M := by
  have hp := prod_nonneg (s := univ) fun l _ =>
    mul_nonneg (ht.trans (ha l)) (ht.trans (hb l))
  rcases ht.eq_or_lt with rfl|ht
  · simp only [neg_zero,zero_mul,sum_const_zero,mul_zero,add_zero,sub_zero]
    positivity
  have pa (l) := ht.trans_le (ha l)
  have pb (l) := ht.trans_le (hb l)
  have pr := prod_pos (s := univ) fun l _ => mul_pos (pa l) (pb l)
  let g := (∏ l, a l * b l)^(2/3:ℝ)
  have hg : 0 < g := rpow_pos_of_pos pr _
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos (div_pos hg hM) ht)) ht.le
  rw [log_div (div_pos hg hM).ne' ht.ne',log_div hg.ne' hM.ne',
    mul_sub t _ 1,mul_div_cancel₀ _ ht.ne',mul_one] at h
  have he : log g = (2/3)*((∑ l, log (a l)) + ∑ l, log (b l)) := by
    unfold g
    rw [log_rpow pr,prod_mul_distrib,
      log_mul (prod_pos (fun l _ => pa l)).ne' (prod_pos (fun l _ => pb l)).ne',
      log_prod (fun l _ => (pa l).ne'),log_prod (fun l _ => (pb l).ne')]
  rw [he] at h
  rw [← mul_sum,← mul_sum]
  change _ ≤ g/M
  linarith

/-- Compare on finite subsets first. Thus no approximation of conditional
entropies by rational laws or finite truncations is needed. -/
lemma entropy_bound {P : I → ℝ} (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * log (P i)))
    {w v : Axis → I → ℝ} {A B : Axis → ℝ} {M : ℝ} (hM : 0 < M)
    (hw : ∀ l i, P i ≤ w l i) (hv : ∀ l i, P i ≤ v l i)
    (ha : ∀ l, HasSum (fun i => -P i * log (w l i)) (A l))
    (hb : ∀ l, HasSum (fun i => -P i * log (v l i)) (B l))
    (h : ∀ s : Finset I, ∑ i ∈ s, score w v i ≤ M) :
    entropy P - (2/3)*((∑ l, A l) + ∑ l, B l) ≤ log M := by
  have f := hasSum_sum (s := univ) fun l _ => ha l
  have g := hasSum_sum (s := univ) fun l _ => hb l
  have t : entropy P - (2/3)*((∑ l, A l) + ∑ l, B l) - 1 * log M + 1 ≤ 1 := by
    apply hasSum_le_of_sum_le
      (((he.hasSum.sub ((f.add g).mul_left (2/3))).sub (hs.mul_right (log M))).add hs)
    intro s
    apply le_trans _ (show (∑ i ∈ s, score w v i/M) ≤ 1 by
      rw [← sum_div,div_le_one hM]; exact h s)
    exact sum_le_sum fun i _ => tangent (hn i) hM (fun l => hw l i) (fun l => hv l i)
  linarith

lemma first_label {U : Type} {X : I → U} {Y : I → ℤ} {w : I → ℝ}
    (h : Cost X Y w) : Cost X (fun i (_ : Unit) => Y i) w := by
  refine ⟨h.1,fun i => ?_⟩
  obtain ⟨f,hf,he⟩ := h.2 i
  refine ⟨fun y => f (y ()),⟨fun _ => hf.nn _,fun s => ?_⟩,he⟩
  apply le_trans _ (hf.bound (s.image (fun y => y ())))
  rw [sum_image (by intro a _ b _ e; exact funext fun _ => e)]

lemma scalar_bound {p k : ℕ} [NeZero p] [NeZero k]
    {T : Axis → I → Fin k → ℤ} {X : Axis → I → Space p k} {L : Axis → I → ℤ}
    (ht : Balanced T) (hx : Balanced X) (hl : Balanced L) (hi : Function.Injective (triple T))
    {w v : Axis → I → ℝ} (hw : ∀ l, Cost (X l) (L l) (w l))
    (hv : ∀ l, Cost (context X L l) (T l) (v l)) (s : Finset I) :
    ∑ i ∈ s, score w v i ≤ theta p ^ k := by
  let Y (l : Axis) (i : s) (_ : Unit) := L l i
  have hY : Balanced Y := fun i => funext fun _ => hl i
  have a : Balanced (fun l (i : s) => X l i) := fun i => hx i
  have b : Balanced (fun l (i : s) => T l i) := fun i => ht i
  rw [← sum_attach, ← Fintype.card_fin k]
  apply weighted_bound (A := ↥s) (w := fun l i => w l i) (v := fun l i => v l i)
    a hY b (fun _ _ e => Subtype.ext (hi e))
  · exact fun l => (first_label (hw l)).pre Subtype.val (fun _ _ e => e)
  · intro l
    apply (hv l).pre Subtype.val
    intro i j e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    exact Prod.ext e₁ (funext fun r => congrFun (congrFun e₂ r) ())
  · intro i
    have h := prod_nonneg (s := univ) fun l _ => mul_nonneg ((hw l).1 i) ((hv l).1 i)
    rw [score,← rpow_mul_natCast h,
      show (2/3:ℝ)*(↑(3:ℕ)) = ((2:ℕ):ℝ) by norm_num,rpow_natCast]

/-- Cyclically permuting the three copies gives mean costs across the axes. -/
lemma average_cost {p k : ℕ} [NeZero p] [NeZero k]
    {P : I → ℝ} (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * log (P i)))
    {T : Axis → I → Fin k → ℤ} {X : Axis → I → Space p k} {L : Axis → I → ℤ}
    (ht : Balanced T) (hx : Balanced X) (hl : Balanced L) (hi : Function.Injective (triple T)) :
    entropy P - (2/3)*((∑ l, condEntropy P (L l) (X l)) +
      ∑ l, condEntropy P (T l) (context X L l)) ≤ k * log (theta p) := by
  have u := entropy_bound hn hs he (pow_pos (theta_pos p) k)
    (fun l => conditional_ge hn hs (X l) (L l))
    (fun l => conditional_ge hn hs (context X L l) (T l))
    (fun l => conditional_sum hn hs he (X l) (L l))
    (fun l => conditional_sum hn hs he (context X L l) (T l))
    (scalar_bound ht hx hl hi (fun l => conditional_cost hn hs.summable (X l) (L l))
      (fun l => conditional_cost hn hs.summable (context X L l) (T l)))
  rwa [log_pow] at u

lemma two_stage {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    {P : I → ℝ} (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * log (P i)))
    {T : Axis → I → Fin k → ℤ} {L : Axis → I → ℤ}
    (ht : Balanced T) (hl : Balanced L) (hi : Function.Injective (triple T)) :
    let X (l : Axis) (i : I) (j : Fin k) := (T l i j : ZMod p)
    entropy P - 2 * maxAxis (fun l => condEntropy P (L l) (X l)) -
      2 * maxAxis (fun l => condEntropy P (T l) (context X L l)) ≤ k * log (theta p) := by
  intro X
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hx : Balanced X := by
    intro i
    funext j
    change (T 0 i j : ZMod p) + T 1 i j + T 2 i j = 0
    rw [← Int.cast_add,← Int.cast_add,
      show T 0 i j + T 1 i j + T 2 i j = 0 from congrFun (ht i) j,Int.cast_zero]
  have b (f : Axis → ℝ) : ∑ l, f l ≤ 3 * maxAxis f := by
    have h : ∑ l, f l ≤ ∑ _ : Axis, maxAxis f :=
      sum_le_sum fun l hl => le_sup' f hl
    simpa [Axis] using h
  refine le_trans ?_ (average_cost hn hs he ht hx hl hi)
  linarith only [b (fun l => condEntropy P (L l) (X l)),
    b (fun l => condEntropy P (T l) (context X L l))]

end Corners.Coding
