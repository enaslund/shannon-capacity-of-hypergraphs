module

public import F5Lines.Centers

/-!
# Weights before the parity test

Use integer weights a and b for blank and nonblank positions. A good
word contributes its weight to ten plain copies and N marked copies.
Any other word has eleven plain copies and no marked copies.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Finset
open scoped Classical

variable {t : ℕ} (a b : ℕ)

def cost (d : Letter) := if d = 0 then a else b
def localWeight (v : Chunk t) := ∏ j, cost a b (v j)
def weight (w : Word t) := ∏ c, localWeight a b (w c)

theorem local_total (t : ℕ) : ∑ v : Chunk t, localWeight a b v = (a+2*b)^t := by
  unfold localWeight
  rw [← Fintype.prod_sum (fun (_ : Fin t) d => cost a b d)]
  have e : ∑ d, cost a b d = a+2*b := by
    rw [Fin.sum_univ_three]
    simp [cost]
    ring
  simp [e]

theorem total (t : ℕ) : ∑ w : Word t, weight a b w = (a+2*b)^(t*11) := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Hue) v => localWeight a b (t := t) v)]
  simp [local_total, Hue, pow_mul]

theorem price_entry (i : Entry t) :
    (ambient t a b).wt (place a b i) = (weight a b i.val.1 : ℝ) := by
  change 1 * (∏ c : Hue, ∏ d : Fin t, max (w5 a b (output i (toLex (c, d)))) 0) = _
  simp only [weight, localWeight, Nat.cast_prod, one_mul]
  refine prod_congr rfl fun c _ => prod_congr rfl fun d _ => ?_
  have e : ∀ x : Letter, (extra x = 0 ↔ x = 0) ∧ (base x = 0 ↔ x = 0) := by decide
  simp only [output, w5]
  split <;> simp [(e _).1, (e _).2, cost, atSite] <;> split <;> positivity

private theorem sum_restrict {ι : Type} [Fintype ι] {p : ι → Prop} [DecidablePred p]
    [Fintype {i // p i}] (f : ι → ℝ) :
    ∑ i : {i // p i}, f i.val = ∑ i, if p i then f i else 0 := by
  rw [← sum_subtype (univ.filter p) (by simp), sum_filter]

theorem mass_eq (t : ℕ) (p : Bool) :
    (layer t a b).mass p = ∑ w : Word t, ∑ j : Key ⊕ Site t,
      if allowed (w, j) ∧ j.isRight = p then (weight a b w : ℝ) else 0 := by
  change (∑ i : {i : Entry t // tag i = p}, (ambient t a b).wt (place a b i.val)) = _
  simp only [price_entry]
  rw [sum_restrict (p := fun i : Entry t => tag i = p) (fun i => (weight a b i.val.1 : ℝ))]
  unfold tag
  rw [
    sum_restrict (p := allowed (t := t))
      (fun i => if i.2.isRight = p then (weight a b i.1 : ℝ) else 0), Fintype.sum_prod_type]
  simp [ite_and]

def removed (t : ℕ) := ∑ w : Word t, if good w then weight a b w else 0
def markedMass (t : ℕ) := ∑ w : Word t, if good w then N w * weight a b w else 0

theorem marked_eq (t : ℕ) : (layer t a b).mass true = (markedMass a b t : ℝ) := by
  rw [mass_eq]
  simp only [markedMass, Nat.cast_sum, Fintype.sum_sum_type]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : good w
  · simp [allowed, good, h.1, h.2, ← sum_filter, selected_card]
  · simp [allowed, h]

theorem plain_eq (t : ℕ) :
    (layer t a b).mass false + removed a b t = ((11 * (a+2*b)^(t*11) : ℕ) : ℝ) := by
  rw [mass_eq, ← total]
  simp only [removed, Nat.cast_sum, Nat.cast_mul, mul_sum, ← sum_add_distrib, Fintype.sum_sum_type]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : good w
  · simp only [allowed, Sum.isRight_inl, Sum.isRight_inr, good, h.1, h.2, true_and, and_true,
      Bool.true_eq_false, and_false, ↓reduceIte, sum_const_zero, add_zero, Nat.cast_ofNat]
    have add := Fintype.sum_ite_eq (check w) (fun _ => (weight a b w : ℝ))
    refine (congrArg (_ + ·) add.symm).trans ?_
    rw [← sum_add_distrib]
    trans ∑ _ : Key, (weight a b w : ℝ)
    · refine sum_congr rfl fun i _ => ?_
      by_cases e : check w = i <;> simp [e]
    · simp [Key, ZMod.card]
  · simp [allowed, h, Key, ZMod.card]

end Shannon.Lines.Mark
