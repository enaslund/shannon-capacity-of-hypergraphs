module

public import F5Lines.Transfer

/-!
# Pricing the two outputs

Apply the quotient rule successively to the fine digit, to the coarse
letter, and to the output bit. Nonnegative weights allow empty roles.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Table
open Box Finset

def U (a b c f z : ℝ) := 2 * ((a+b)*z+c+f)
def L (V : Price) (a b c z : ℝ) := V.v (H (a+c*z) (b+c*z) (c*z))
def Y (V : Price) (a b c f z : ℝ) := V.v (J (L V a b c z) (f*z))

abbrev host (a b c f z) := block a b c f ⊗₅ B 1 z ⊗₅ zeroSum

def cell (a b c f z) (i : Cell) : (host a b c f z).A := (role i, input i, last i)

abbrev table (a b c f z) := (host a b c f z).pull (cell a b c f z)

variable {a b c f z : ℝ}

def pay (a b c f z : ℝ) (i : Cell) : ℝ := w a b c f (role i) * bitWt 1 z (input i)

theorem paid (hw : ∀ i, 0 ≤ w a b c f i) (hz : 0 ≤ z) (i : Cell) :
    (table a b c f z).wt i = pay a b c f z i := by
  change max (w a b c f (role i)) 0 * (max (bitWt 1 z (input i)) 0 * 1) = _
  rw [max_eq_left (hw _), mul_one, max_eq_left (by unfold bitWt; split <;> positivity)]
  rfl

abbrev first (i : Cell) := True ∧ out i = false
abbrev second (i : Cell) := True ∧ out i = true
abbrev middle (i : Cell) := second i ∧ inner i = 0

theorem total₀ : ∑ i, (if first i then pay a b c f z i else 0) = U a b c f z := by
  rw [← sum_filter, show univ.filter first = {0, 1, 2, 3, 4, 5, 6, 7} by decide +kernel]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  change a*z + (a*z + (b*z + (b*z + (c*1 + (c*1 + (f*1 + f*1)))))) = _
  unfold U
  ring

theorem total₁ (j : D) :
    ∑ i, (if middle i ∧ fine i = j then pay a b c f z i else 0) =
      w4 (a+c*z) (b+c*z) (c*z) j := by
  rw [← sum_filter]
  fin_cases j
  · erw [show univ.filter (fun i => middle i ∧ fine i = 0) = {8, 10} by decide +kernel,
      sum_pair (by decide)]
    change a*1+c*z = a+c*z
    ring
  · erw [show univ.filter (fun i => middle i ∧ fine i = 1) = {9, 11} by decide +kernel,
      sum_pair (by decide)]
    change b*1+c*z = b+c*z
    ring
  · erw [show univ.filter (fun i => middle i ∧ fine i = 2) = {12} by decide +kernel, sum_singleton]
    rfl
  · erw [show univ.filter (fun i => middle i ∧ fine i = 3) = {13} by decide +kernel, sum_singleton]
    rfl

theorem total₂ (j : F) (hj : j ≠ 0) :
    ∑ i, (if second i ∧ inner i = j then pay a b c f z i else 0) = f*z := by
  have h : ∀ j : F, j ≠ 0 →
      ∃ i : Cell, univ.filter (fun k => second k ∧ inner k = j) = {i} ∧
        role i = 3 ∧ input i = true := by
    decide +kernel
  obtain ⟨i, hi, hr, hs⟩ := h j hj
  rw [← sum_filter, hi, sum_singleton, pay, hr, hs]
  rfl

variable (V : Price)

theorem transfer (hw : ∀ i, 0 ≤ w a b c f i) (hz : 0 ≤ z) :
    V.v (B (U a b c f z) (Y V a b c f z)) ≤
      V.v (block a b c f) * (V.v (B 1 z) * V.v zeroSum) := by
  let G := table a b c f z
  have row (x : Row → Cell) (h : G.rel x) := valid_all x h.2.2 h.2.1 h.1
  have two (x : Row → Cell) (h : ∀ i, second (x i)) : ones (out ∘ x) = 5 := by
    simp [ones, fun i => (h i).2]
  have mid (x : Row → Cell) (h : G.rel x) (e : ∀ i, middle (x i)) :
      Z ((digit ∘ fine) ∘ x) ∧ (Flat (fine ∘ x) → Flat x) :=
    ((row x h).2.2 (two x fun i => (e i).1)).2.2 (by simp [zeros, fun i => (e i).2])
  have part (p : Cell → Prop) [hp : DecidablePred p]
      (e : ∀ x, G.rel x → (∀ i, p (x i)) → Flat x) :
      (∑ i, if p i then pay a b c f z i else 0) ≤ V.v (G.sub p) := by
    simp_rw [← paid hw hz]
    exact @Price.part V G p hp e
  have finePrice : L V a b c z ≤ V.v (G.sub middle) := by
    refine V.split G four middle fine _ (fun x h e => (mid _ h e).1) (fun j => ?_)
    change D at j
    rw [← total₁ (f := f)]
    apply part
    intro x h e
    exact (mid _ h fun i => (e i).1).2 fun t u => (e t).2.trans (e u).2.symm
  have coarsePrice : Y V a b c f z ≤ V.v (G.sub second) := by
    refine V.split G five second inner _ (fun x h e => ((row x h).2.2 (two x e)).1) ?_
    intro j
    change F at j
    by_cases hj : j = 0
    · subst j
      exact finePrice
    rw [w5, ite_eq_right hj, ← total₂ j hj]
    apply part
    intro x h e
    apply ((row x h).2.2 (two _ fun i => (e i).1)).2.1
    · rw [show inner ∘ x = fun _ => j from funext fun i => (e i).2]
      simp [zeros, hj]
    · exact fun t u => (e t).2.trans (e u).2.symm
  rw [← V.prod, ← V.prod]
  have hG : V.v (G.sub (fun _ => True)) ≤ V.v G :=
    V.mono ⟨Subtype.val, fun _ => id, fun _ => le_rfl⟩
  refine le_trans ?_ (hG.trans (V.mono ((host a b c f z).includeMap (cell a b c f z))))
  refine V.split G bits (fun _ => True) out _ (fun x h _ => (row x h).1) ?_
  intro j
  change Bool at j
  cases j
  · change U a b c f z ≤ V.v (G.sub first)
    rw [← total₀]
    exact part _ fun x h e => (row x h).2.1 (by simp [ones]; exact fun i => (e i).2)
  · exact coarsePrice

end Shannon.Lines.Table
