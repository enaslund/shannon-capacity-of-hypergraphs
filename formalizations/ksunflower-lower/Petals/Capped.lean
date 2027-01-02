module

public import Petals.Rank

/-! # Comparing a reference row to the rest of a fractional reading -/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Block
open Real Finset

/-- The parameter is the square root of the discount on a difference. -/
def cap (l x : ℝ) := min 1 (l^2 * max x 0)

/-- At every discount the total capped deficit is small. -/
def Balanced {ι : Type} (K : ℝ) (s : Finset ι) (μ r : ι → ℝ) : Prop :=
  ∀ a ∈ s, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    (∑ i ∈ s, μ i * cap l (r a - r i)) ≤ l^2*K + 2*l*√K

namespace Parameters
variable {m : ℕ} {K : ℝ} (P : Parameters K m) {z w : Word m} {r t g l : ℝ}

/-- If the first term does not already pay the cap, the cross term
in the comparison can be charged at a cost proportional to l. -/
private lemma cross_term {x s : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hx' : x ≤ K/18)
    (hl : 0 ≤ l) (hs : 1/2 ≤ s) (h : l^2*s*x ≤ 1) :
    l^2 * (x/K) ≤ l/(3*√K) := by
  have h1 : l^2*x ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg l) hx),h,
      mul_nonneg (sq_nonneg l) hx]
  have h2 : 3*l*x ≤ √K := by
    apply le_of_sq_le_sq _ (sqrt_nonneg K)
    rw [sq_sqrt hK.le]
    nlinarith only [mul_le_mul_of_nonneg_right h1 hx, hx', hK]
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hl (sqrt_nonneg K))
  have h4 := sq_sqrt hK.le
  field_simp
  nlinarith only [h3, congrArg (l * ·) h4, hl,h2]

lemma capped (hz : P.Good z) (hw : P.Good w)
    (hr : |r| ≤ K/36) (ht : |t| ≤ K/36) (hl : 0 ≤ l)
    (hg : 0 ≤ g) (hg' : g ≤ loss P.b w z) :
    cap l (P.F z r - P.F w t + (1 - |r|/K)*g) ≤
      cap (l*√(P.slope z r)) (r-t) + l^2*(1 + |r|/K)*loss P.b z w +
        l/(3*√K)*(loss P.b z w + g) := by
  have hK := P.pos
  have hn := loss_nonneg P.b0 z w
  have hs := (P.slope_range hz hr).1
  have hs0 : 0 ≤ P.slope z r := by linarith
  have hx := le_max_right (r-t) 0
  have hx' : max (r-t) 0 ≤ K/18 := by
    apply max_le <;> linarith [le_abs_self r,neg_le_abs t]
  unfold cap
  rw [mul_pow,sq_sqrt hs0]
  rcases le_total 1 (l^2*P.slope z r * max (r-t) 0) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  rw [min_eq_right h]
  apply (min_le_right _ _).trans
  rw [mul_max_of_nonneg _ _ (sq_nonneg l), mul_zero]
  refine max_le ?_ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (P.compare hw hr ht hg hg') (sq_nonneg l)
  have h2 := mul_le_mul_of_nonneg_right (cross_term hK hx hx' hl hs h) (add_nonneg hn hg)
  linarith only [h1,h2]

variable {ι : Type} {s : Finset ι} {μ R : ι → ℝ} {Z : ι → Word m} {a : ι}

/-- Sum the comparisons. Only the input ranks and the lost and gained
weights of a single block occur on the right. -/
lemma total (hm : ∀ i ∈ s, 0 < μ i) (ha : a ∈ s) (hr : ∀ i ∈ s, |R i| ≤ K/36)
    (hz : ∀ i ∈ s, P.Good (Z i)) (h : Balanced K s μ R)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (gain : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ gain i ∧ gain i ≤ loss P.b (Z i) (Z a))
    (hL : (∑ i ∈ s, μ i * loss P.b (Z a) (Z i)) ≤ K/2) :
    (∑ i ∈ s, μ i * cap l (P.F (Z a) (R a) - P.F (Z i) (R i) +
      (1 - |R a|/K)*gain i)) ≤
    l^2 * (P.q*K - P.M (Z a) - |R a| + ∑ i ∈ s, μ i * loss P.b (Z a) (Z i)) +
      2*l*√K + l/(3*√K)*(∑ i ∈ s, μ i * gain i) := by
  let u := P.slope (Z a) (R a)
  let L (i : ι) := loss P.b (Z a) (Z i)
  have hK := P.pos
  have hu : 1/2 ≤ u ∧ u ≤ 4/5 := P.slope_range (hz _ ha) (hr _ ha)
  have hs : √u ≤ 9/10 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [hu.2]⟩
  have hs' : l*√u ≤ 1 :=
    (mul_le_of_le_one_left (sqrt_nonneg u) hl1).trans (by linarith)
  have hb := h a ha _ (by positivity : 0 ≤ l*√u) hs'
  rw [mul_pow, sq_sqrt (by linarith [hu.1] : 0 ≤ u)] at hb
  have e1 : u*K = P.q*K - (P.M (Z a) + 3*|R a|/2) := by
    unfold u slope
    rw [sub_mul, div_mul_cancel₀ _ hK.ne']
  have e2 : (|R a|/K) * (∑ i ∈ s, μ i * L i) ≤ |R a|/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    change (∑ i ∈ s, μ i * L i) ≤ _ at hL
    linarith only [mul_le_mul_of_nonneg_left hL (abs_nonneg (R a)),
      mul_nonneg (abs_nonneg (R a)) hK.le]
  have e3 : l/(3*√K) * (∑ i ∈ s, μ i * L i) ≤ l*√K/6 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    change (∑ i ∈ s, μ i * L i) ≤ _ at hL
    linarith only [mul_le_mul_of_nonneg_left hL hl, congrArg (l * ·) (sq_sqrt hK.le),
      mul_nonneg hl hK.le]
  have e4 := mul_le_mul_of_nonneg_right hs (mul_nonneg hl (sqrt_nonneg K))
  apply le_trans (sum_le_sum (s := s) fun i hi =>
    mul_le_mul_of_nonneg_left (P.capped (hz _ ha) (hz i hi) (hr _ ha) (hr i hi) hl
      (hg i hi).1 (hg i hi).2) (hm i hi).le)
  have swap (c : ℝ) (v : ι → ℝ) :
      (∑ i ∈ s, μ i * (c * v i)) = c * (∑ i ∈ s, μ i * v i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [mul_add, sum_add_distrib]
  simp only [swap]
  unfold L u at *
  linarith only [hb, congrArg (l^2 * ·) e1, mul_le_mul_of_nonneg_left e2 (sq_nonneg l),
    e3, e4, mul_nonneg hl (sqrt_nonneg K)]

end Parameters
end Shannon.Petals.Block
