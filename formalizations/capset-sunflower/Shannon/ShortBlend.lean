module

public import Shannon.ShortRecurrence
public import Shannon.WaveRank

@[expose] public section

/-!
# Averaging the two rank tests

Averaging the inputs to a signed comparison before applying it gives
a lower bound. Increasing both arms by d raises the comparison by at
most d. We track both estimates in the same induction, with d = 0 for
midpoint convexity and coincident inputs for the slope bound.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active

variable (V : Global cap) {u v w d : ℝ}

private lemma compare {a b c x y r s : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hr : r ≤ (b + x) / 2 + d) (hs : s ≤ (c + y) / 2 + d) :
    A V a r s ≤ (A V a b c + A V a x y) / 2 + d := by
  have e : A V a r s ≤ 1 * A V a ((b + x) / 2) ((c + y) / 2) + d * A V 0 1 1 := by
    apply signed.mix V _ _ zero_le_one hd
    · intro i; fin_cases i <;> simp [hr, hs]
    · intro i; fin_cases i <;> simp <;> positivity
    · intro i; fin_cases i <;> simp
  have f := A_mix V a b c x y (1 / 2) (1 / 2) ha hb hc hx hy
    (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 / 2 * b + 1 / 2 * x = (b + x) / 2 by ring,
    show 1 / 2 * c + 1 / 2 * y = (c + y) / 2 by ring] at f
  linarith only [e, f, mul_le_of_le_one_right hd (signed_endpoint V)]

private def loss : ℕ → ℝ
  | 0 => 3 / 32
  | n + 1 =>
    let x : ℝ := 1 / 2 ^ (n + 3)
    (1 - x) * (1 + x / 2) * loss n

private lemma pair_pos (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ (prefixPrice V u n).1 ∧ 0 ≤ (prefixPrice V u n).2 := by
  obtain ⟨a, b, _⟩ := prefix_bounds V hu.1 hu.2 n
  exact ⟨le_trans (by positivity) a, le_trans (by positivity) (a.trans b)⟩

private lemma prefix_compare (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (hw : w ≤ (u + v) / 2 + d) (n : ℕ) :
    let a := prefixPrice V u n
    let b := prefixPrice V v n
    let c := prefixPrice V w n
    0 ≤ loss n * d ∧ c.1 ≤ (a.1 + b.1) / 2 + loss n * d ∧
      c.2 ≤ (a.2 + b.2) / 2 + loss n * d := by
  induction n with
  | zero =>
    have g := compare V zero_le_one (b := 2 + u) (c := 2 + u) (x := 2 + v) (y := 2 + v)
      (r := 2 + w) (s := 2 + w) (by linarith [hu.1]) (by linarith [hu.1])
      (by linarith [hv.1]) (by linarith [hv.1]) hd (by linarith) (by linarith)
    have a : arm V w ≤ (arm V u + arm V v) / 2 + loss 0 * d := by
      unfold arm gateValue
      rw [loss]
      linarith only [g]
    have p : 0 ≤ loss 0 * d := by rw [loss]; positivity
    have l : 0 ≤ arm V u := (pair_pos V hu 0).1
    have r : 0 ≤ arm V v := (pair_pos V hv 0).1
    exact ⟨p, a, compare V (by norm_num : (0 : ℝ) ≤ 1 / 32) l l r r p a a⟩
  | succ n ih =>
    obtain ⟨hd', hl, hr⟩ := ih
    obtain ⟨a, b⟩ := pair_pos V hu n
    obtain ⟨c, e⟩ := pair_pos V hv n
    let x : ℝ := 1 / 2 ^ (n + 3)
    have hx : 0 ≤ x := by unfold x; positivity
    have hx' : x < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
    have h := compare V (sq_nonneg x) b a e c hd' hr hl
    have p : 0 ≤ loss (n + 1) * d := by
      rw [loss, mul_assoc]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hx'.le) (by positivity)) hd'
    have q : (prefixPrice V w (n + 1)).1 ≤
        ((prefixPrice V u (n + 1)).1 + (prefixPrice V v (n + 1)).1) / 2 + loss (n + 1) * d := by
      have ht := add_le_add hr (mul_le_mul_of_nonneg_left h (show 0 ≤ x / 2 by positivity))
      simp only [prefixPrice, loss]
      unfold x at *
      linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hx'.le)]
    have l := (pair_pos V hu (n + 1)).1
    have r := (pair_pos V hv (n + 1)).1
    have h' := compare V (show 0 ≤ (1 - x ^ 2) * x ^ 2 / 2 by
      apply div_nonneg (mul_nonneg _ (sq_nonneg _)) (by norm_num)
      nlinarith)
      l l r r p q q
    refine ⟨p, q, ?_⟩
    simp only [prefixPrice] at h' ⊢
    unfold x at h'
    linarith only [h']

lemma blend_compare (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (hw : w ≤ (u + v) / 2 + d) :
    blend V w ≤ (blend V u + blend V v) / 2 + 0.084285 * d := by
  have l := (prefix_compare V hu hv hd hw 1).2.2
  have h := (prefix_compare V hu hv hd hw 2).2.2
  norm_num [loss] at l h
  unfold blend
  linarith only [l, h, hd]

lemma blend_bin (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    blend V (bin n f) ≤ bin n (fun i => blend V (f i)) := by
  have bounds (g : ℕ → ℝ) (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
      bin m g ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(bin.const m 0).symm.le.trans (bin.mono _ fun i _ => (hg i).1),
      (bin.mono m (g := fun _ => 1) fun i _ => (hg i).2).trans (bin.const _ _).le⟩
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    let g i := f (i + 1)
    have hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1 := fun i => hf (i + 1)
    have h := blend_compare V (bounds f hf n) (bounds g hg n) le_rfl
      (w := bin (n + 1) f) (by simp [g, bin])
    rw [mul_zero, add_zero] at h
    exact h.trans (div_le_div_of_nonneg_right (add_le_add (ih f hf) (ih g hg)) (by norm_num))

end Shannon.Axial.Wave
