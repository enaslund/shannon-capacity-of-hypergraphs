module

public import Shannon.WebEval
public import Shannon.WebSquare

@[expose] public section

/-!
# Uniform quadratic inputs at the common slope
-/
namespace Shannon.Web.Model
open Tensor Target
open CapFull (P quadratic scaleK small_transfer)
open CapFull.Early (point_top)

variable {V : Global cap} {k t : ℝ} {m : ℕ}

structure Gains (V : Global cap) (k : ℝ) : Prop where
  box : k ∈ Set.Icc (0.096354:ℝ) 0.25
  test : Tested V k

variable (g : Gains V k)
include g

lemma Gains.middle (w : ℝ) (hw : 1 ≤ w) (hu : w ≤ 2) :
    8 + (k*w + 0.499/8*(k*w*(k*w))) ≤ K V 4 4 w := by
  obtain ⟨p,hp,ht⟩ := g.test
  have hk : 0 < k := by linarith [g.box.1]
  have hw' : 0 < w := by linarith
  have q : 0 < K V (1/2) (1/2) (w/8) :=
    (by norm_num : (0:ℝ) < 2*(1/2)).trans_le (K_lower V _ _ (by norm_num))
  have h := quadratic hp.1 (by positivity) (by nlinarith [g.box.2]) q (ht (w/8) (by positivity))
  have e := scaleK V (r := 8) (by norm_num) (w/8)
  rw [show (8:ℝ)/2 = 4 by norm_num,show 8*(w/8) = w by ring] at e
  linarith only [h,e]

lemma Gains.small (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ 0.7*b) :
    a+b+(k+0.499*k^2/68)*(b/40) ≤ K V a b (b/40) := by
  obtain ⟨p,hp,ht⟩ := g.test
  have hk : 0 < k := by linarith [g.box.1]
  have q : 0 < K V (1/2) (1/2) (1/68) :=
    (by norm_num : (0:ℝ) < 2*(1/2)).trans_le (K_lower V _ _ (by norm_num))
  have hb : 0 ≤ b := by linarith
  have h := quadratic hp.1 (by positivity) (by linarith [g.box.2]) q (ht (1/68) (by norm_num))
  have e := scaleK V (r := 3.4*b) (by positivity) (1/68)
  rw [show 3.4*b/2 = 1.7*b by ring,show 3.4*b*(1/68) = b/20 by ring] at e
  linarith only [small_transfer V ha hab,e,mul_le_mul_of_nonneg_left h hb]

omit g in
theorem point_zero (V : Global cap) (hm : 3 ≤ m) :
    (P V)^[m-3] (L0 V) ≤ Points.price V m 0 / 2^m := by
  apply Points.iterate V hm le_rfl (by unfold L0; positivity)
  have hn : 0 ≤ Points.price V 3 0 := zero_le_one.trans (Points.at_least_one V (by decide) 0)
  exact div_le_div_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨hn,Points.Cells.extra_square V⟩) (by norm_num)

theorem point_price (hm : 3 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (P V)^[m-3] (L V k t) ≤ Points.price V m t / 2^m := by
  have hk : 0 ≤ k := by linarith [g.box.1]
  have hw : 1 ≤ S V 1 t := ordered.lower V ![1,t] 0
  have h' : S V 1 t ≤ 2 := by
    refine (ordered.upper V (w := ![1,t]) (by intro i; fin_cases i <;> simp [ht])).trans ?_
    simp [Fin.sum_univ_succ]
    linarith
  have he : 0 ≤ S V 1 t := zero_le_one.trans hw
  apply Points.iterate V hm ht (by unfold L; positivity)
  have hn : 0 ≤ Points.price V 3 t := zero_le_one.trans (Points.at_least_one V (by decide) t)
  have hl := g.middle _ hw h'
  have hp : 0 ≤ 8+(k*S V 1 t+0.499/8*(k*S V 1 t*(k*S V 1 t))) := by positivity
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.sqrt_le_iff.mpr ⟨hn,(S_mono V _ (ordered.nonneg V _) hp
    (hp.trans hl) hl).trans (Points.square V ht)⟩

lemma keep {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : L V k z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold L; positivity,
    (point_price g (le_refl 3) hz.1 hz.2).trans (point_top V 3 hz)⟩

end Shannon.Web.Model
