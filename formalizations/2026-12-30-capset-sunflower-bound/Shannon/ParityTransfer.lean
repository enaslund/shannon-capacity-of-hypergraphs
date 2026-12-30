module

public import Shannon.ParityBlock

@[expose] public section

/-!
# Interleaving single positions and limiting blocks

A finite comparison can be used after any number of blocks.
Its vector of weights is linear in the two input prices and
the remaining normalized mass of the empty mask.
-/

noncomputable section
namespace Shannon.Parity.Claim
open Tensor Target Filter
open scoped Topology

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {w l j : ℕ}
  {B : Block} {a b : ℝ}

private lemma transfer {ι : Type} [Fintype ι] [Nonempty ι] (M : Model ι)
    (F : ℝ → ℝ → ℝ → ι → ℝ) {k : Digit}
    (hj : j ∉ J) (hw : j < w) (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b)
    (pos : ∀ {x y c}, 0 < x → 0 < y → 0 < c → ∀ i, 0 < F x y c i)
    (scale : ∀ i x y c, 0 < c → F x y c i = c * F (x/c) (y/c) 1 i)
    (cont : ∀ i, Continuous (fun p : ℝ × ℝ => F p.1 p.2 1 i))
    (step : ∀ {E : Board} {I : Mask} {x y}, E j = D j → j ∉ I →
       Price V E I 1 x → Price V E I 2 y → Price V E (insert j I) k (M.price V (F x y 1))) :
    Claim V D w B (insert j J) k l (M.price V (F a b (B.q^l))) := by
  have hp := pow_pos B.pos l
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  refine ⟨by simpa [hw] using X.small,
    (pos X.pos Y.pos hp i).trans_le (M.lower V _ i),?_,?_⟩
  · intro e
    rw [e,pow_zero]
    exact step rfl hj (X.base e) (Y.base e)
  obtain ⟨f,hf,H⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  refine ⟨fun n => M.price V (F (f n) (g n) 1),?_,?_⟩
  · have he : F a b (B.q^l) = fun i => B.q^l * F (a/B.q^l) (b/B.q^l) 1 i :=
      funext fun i => scale i _ _ _ hp
    rw [he,M.scale V _ hp.le,mul_div_cancel_left₀ _ hp.ne']
    apply M.tendsto_price
    · filter_upwards [H,G] with n hn hm i
      exact (pos hn.pos hm.pos one_pos i).le
    · intro i
      exact ((cont i).tendsto _).comp (hf.prodMk_nhds hg)
  · filter_upwards [H,G] with n hn hm
    rw [show span w (insert j J) (l*n) = insert j (span w J (l*n)) by
      simp only [span,Finset.insert_union]]
    apply step (ite_eq_left hw) _ hn hm
    simp [span,hj,not_le.mpr hw]

theorem odd (hj : j ∉ J) (hw : j < w)
    (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Claim V D w B (insert j J) 1 l (S V ((D j).total*b) (a+(D j).total*B.q^l)) := by
  have := (D j).positive
  apply transfer ordered (fun x y c => ![(D j).total*y,x+(D j).total*c]) hj hw X Y
  · intro x y c hx hy hc i
    fin_cases i <;> simp <;> positivity
  · intro i x y c hc
    fin_cases i <;> simp <;> field_simp
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro E I x y e h X Y
    simpa only [e,mul_one,S] using odd_step h X Y

theorem even (hj : j ∉ J) (hw : j < w)
    (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Claim V D w B (insert j J) 2 l (S V ((D j).total*a) b) := by
  have := (D j).positive
  apply transfer ordered (fun x y _ => ![(D j).total*x,y]) hj hw X Y
  · intro x y c hx hy hc i
    fin_cases i <;> simp <;> positivity
  · intro i x y c hc
    fin_cases i <;> simp <;> field_simp
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro E I x y e h X Y
    simpa only [e,S] using even_step h X Y

theorem trit (hj : j ∉ J) (hw : j < w) (ht : (D j).trit)
    (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Claim V D w B (insert j J) 2 l (K V ((D j).weight*a) ((D j).weight*a) b) := by
  have := (D j).pos
  apply transfer ternary (fun x y _ => ![(D j).weight*x,(D j).weight*x,y]) hj hw X Y
  · intro x y c hx hy hc i
    fin_cases i <;> simp <;> positivity
  · intro i x y c hc
    fin_cases i <;> simp <;> field_simp
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro E I x y e h X Y
    simpa only [e,K] using trit_step h (show (E j).trit by rwa [e]) X Y

end Shannon.Parity.Claim
