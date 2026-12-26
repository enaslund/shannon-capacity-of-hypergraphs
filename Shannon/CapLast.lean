module

public import Shannon.CapBest

@[expose] public section

/-!
# Prescribed ranks five to thirty-two

Rescale four more signed prices after dimension five. From dimension
ten onwards use the certified linear minorant at the signed edge.
-/

noncomputable section
namespace Shannon.CapFull
open Tensor Target Flags Layer.Active
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [scoped instance] Shannon.Flags.wordModule
attribute [local instance] Shannon.Layer.maps

variable {V : Global cap} {k : ℝ} {E : Type} [AddCommGroup E] [Module F E] [Finite E]

private def next (V : Global cap) (x f : ℝ) :=
  let t := (1-x)*(1+x/2)*f
  A V ((1-x)*x^2/2) t t + x^3/2

private lemma pair (V : Global cap) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    A V a b b ≤ a+b := by
  rcases hb.eq_or_lt with e|b'
  · subst b
    have h : ∀ j, 0 ≤ ![a,0,0] j := by intro j; fin_cases j <;> simp [ha.le]
    exact (signed.upper V h).trans (by simp [Fin.sum_univ_succ])
  exact Layer.pair_le V ha b'

private lemma next_box (V : Global cap) {x f : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hf : 0 ≤ f ∧ f ≤ 1/2) : 0 ≤ next V x f ∧ next V x f ≤ 1/2 := by
  have hb := sub_pos.mpr hx'
  have h := hf.1
  constructor
  · exact add_nonneg (signed.nonneg V _) (by positivity : 0 ≤ x^3/2)
  have h₂ := pair V (show 0 < (1-x)*x^2/2 from by positivity)
    (show 0 ≤ (1-x)*(1+x/2)*f from by positivity)
  unfold next
  linarith only [h₂,mul_le_mul_of_nonneg_left hf.2
    (show 0 ≤ (1-x)*(1+x/2) from by positivity),mul_pos hx hb]

private lemma norm (V : Global cap) {x v f : ℝ} {j : ℕ}
    (ex : x = 1 / 2^j) (hx : x ≤ 1)
    (e : (1-x)*(1+x/2)*f = (1-x)*x^2/24*v) :
    next V x f = active j (A V 12 v v) := by
  have hn : 0 ≤ (1-x)*x^2/24 := by have := sub_nonneg.mpr hx; positivity
  unfold next active
  dsimp only
  rw [← ex,e,show (1-x)*x^2*A V 12 v v/24 = (1-x)*x^2/24*A V 12 v v by ring,A,A,← signed.scale V _ hn]
  congr 2
  funext i
  fin_cases i <;> simp
  ring

private structure Retained (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (V : Global cap) (n : ℕ) (f : ℝ) : Prop where
  valid : Bound E V n f
  box : 0 ≤ f ∧ f ≤ 1/2

private lemma fraction (n : ℕ) :
    0 < (1:ℝ)/2^(n+1) ∧ (1:ℝ)/2^(n+1) < 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).mpr
    (one_lt_pow₀ (by norm_num) (by omega))⟩

private lemma Retained.step {n : ℕ} {f : ℝ} (h : Retained E V n f) :
    Retained E V (n+1) (next V (1/2^(n+1)) f) :=
  ⟨ordinary h.valid,next_box V (fraction n).1 (fraction n).2 h.box⟩

/-- Signed value after n ordinary extensions of a dimension-five seed. -/
def later (V : Global cap) (d₅ : ℝ) : ℕ → ℝ
  | 0 => d₅
  | n+1 =>
    let u := extend (n+6) (later V d₅ n)
    A V 12 u u

private lemma to_nine {w : ℝ} (h₅ : Retained E V 5 (active 5 w)) (n : ℕ) :
    Retained E V (n+5) (active (n+5) (later V w n)) := by
  induction n with
  | zero => exact h₅
  | succ n ih =>
    have H := ih.step
    have he : (1:ℝ)/2^(n+6) ≤ 1 := (fraction (n+5)).2.le
    rw [norm V (j := n+6) (v := extend (n+6) (later V w n)) rfl he (by
      unfold active extend
      have e : (1:ℝ)/2^(n+5) = 2*(1/2^(n+6)) := by
        rw [show n+6 = n+5+1 by omega, pow_succ]
        ring
      rw [e]
      ring)] at H
    exact H

private def kept (w : ℝ) (j : ℕ) :=
  (↑(tail j).1 : ℝ)*w + ↑(tail j).2

private lemma last {w : ℝ} (hi : capacity C3 ≤ 2.24222) (h : Retained E V 9 (active 9 w)) (j : ℕ) :
    Retained E V (j+9) (kept w j) := by
  induction j with
  | zero =>
    rw [Nat.zero_add,show kept w 0 = active 9 w by
      simp only [kept,tail,active]
      push_cast
      ring]
    exact h
  | succ j ih =>
    let x : ℝ := 1/2^(j+10)
    have hx : 0 < x := (fraction (j+9)).1
    have hy : 0 < 1-x := sub_pos.mpr (fraction (j+9)).2
    have ht := ih.box.1
    have eq : kept w (j+1) = (1-x)*(1+x/2)*kept w j +
        0.87127*((1-x)*x^2/2) + x^3/2 := by
      unfold kept x
      rw [tail]
      dsimp only
      push_cast
      ring
    have lower : kept w (j+1) ≤ next V x (kept w j) := by
      rw [eq]
      exact add_le_add (signed_edge V hi (by positivity) (by positivity)) le_rfl
    have nn : 0 ≤ kept w (j+1) := by rw [eq]; positivity
    exact ⟨Valued.weaken ih.step.valid lower,nn,lower.trans ih.step.box.2⟩

/-- Propagate any valid seed through the ordinary ranks and the signed edge. -/
theorem tail_of_five {w : ℝ} (hi : capacity C3 ≤ 2.24222)
    (box : 0 ≤ active 5 w ∧ active 5 w ≤ 1/2)
    (hb : ∀ (ι : Type) [Fintype ι], Bound (ι → F) V 5 (active 5 w)) :
    (tailA:ℝ)*later V w 4 + ↑tailB ≤ best V := by
  have hg (ι : Type) [Fintype ι] : Retained (ι → F) V 32 (kept (later V w 4) 23) :=
    last hi (to_nine ⟨hb ι,box⟩ 4) 23
  have hm := (hg Unit).box
  have e : (tailA:ℝ)*later V w 4 + ↑tailB = (1-1/2^33)*kept (later V w 4) 23 := by
    unfold tailA tailB kept
    push_cast
    ring
  rw [e]
  apply le_csSup (bounded V)
  have nn : 0 ≤ (1-1/2^33)*kept (later V w 4) 23 := mul_nonneg (by norm_num) hm.1
  have up : (1-1/2^33)*kept (later V w 4) 23 ≤ 1/2 :=
    (mul_le_of_le_one_left hm.1 (by norm_num)).trans hm.2
  have hh := one (fun ι _ => (hg ι).valid) (by decide) nn up le_rfl
  exact ⟨nn,up,mixed hh⟩

theorem tail_control (hi : capacity C3 ≤ 2.24222)
    (box : 0 ≤ f4 V k ∧ f4 V k ≤ 1/2)
    (hb : ∀ (ι : Type) [Fintype ι], Bound (ι → F) V 4 (f4 V k)) :
    (tailA:ℝ)*v9 V k + ↑tailB ≤ best V := by
  have five (ι : Type) [Fintype ι] : Retained (ι → F) V 5 (f5 V k) := by
    have h₄ : Retained (ι → F) V 4 (f4 V k) := ⟨hb ι,box⟩
    have H := h₄.step
    rw [norm V (j := 5) (v := D V k) rfl (by norm_num) (by
      unfold D
      ring)] at H
    exact H
  exact tail_of_five (w := d V k) hi (five Unit).box (fun ι _ => (five ι).valid)

end Shannon.CapFull
