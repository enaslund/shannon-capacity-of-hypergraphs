module

public import F2Corners.Reduction

/-!
# The pair-marginal bound

For a rational law represented by u, L is the available entropy,
A the total label demand and D the omitted information. All three
are multiplied by the same denominator, and use natural logarithms.
-/

@[expose] public section
noncomputable section
namespace F2Corners
open scoped Classical
open Real Filter Topology Word

variable {J S : Type} [Fintype J] [Fintype S] (u : J → Triple S) (c : S → Color)

/-- Sum of the three conditional entropies given the complementary pair. -/
def eta := (entropy u - entropy (yz ∘ u)) + (entropy u - entropy (xz ∘ u)) +
  (entropy u - entropy (xy ∘ u))

/-- Entropy retained after restricting the three symbol lists. -/
def L := entropy u - eta u

/-- Total demand before deducting information in the physical coordinates. -/
def A := entropy (x ∘ u) + entropy (y ∘ u) + entropy (z ∘ u) - eta u

/-- Omit the y label on the low bit and the z label on the remaining bits. -/
def D := entropy (low ∘ c ∘ y ∘ u) +
  (entropy (c ∘ z ∘ u) - entropy (low ∘ c ∘ z ∘ u))

private lemma fan_limit {T U : Type} [Fintype T] [Fintype U] (v : J → T) (g : T → U) :
    Tendsto (fun n : ℕ => log (fan (rep n v) g) / n) atTop
      (𝓝 (entropy v - entropy (g ∘ v))) := by
  apply ((type_limit v).sub (type_limit (g ∘ v))).congr'
  exact Eventually.of_forall fun n => by simp only [log_fan, sub_div]; rfl

private lemma loss_limit :
    Tendsto (fun n : ℕ => loss (rep n u) / n) atTop (𝓝 (eta u)) := by
  simp only [loss, add_div]
  exact ((fan_limit u yz).add (fan_limit u xz)).add (fan_limit u xy)

omit [Fintype S] in
private lemma width_limit :
    Tendsto (fun n : ℕ => width (rep n u) c / n) atTop (𝓝 (D u c)) := by
  simp only [width, add_div]
  exact (type_limit (low ∘ c ∘ y ∘ u)).add (fan_limit (c ∘ z ∘ u) low)

private lemma demand_limit :
    Tendsto (fun n : ℕ => demand (rep n u) / n) atTop (𝓝 (A u)) := by
  simp only [demand, sub_div, add_div]
  exact (((type_limit (x ∘ u)).add (type_limit (y ∘ u))).add
    (type_limit (z ∘ u))).sub (loss_limit u)

/-- The growth constant is at least 2^(L/D) when D is positive. -/
theorem entropy_bound (h : Colored u c) (rigid : ∀ n, Rigid (rep n u))
    (budget : A u < 3 * D u c) : L u * log 2 ≤ D u c * rate := by
  have ok := (demand_limit u).eventually_lt ((width_limit u c).const_mul 3) budget
  have cost (t : ℝ) : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo := ((type_limit u).sub (loss_limit u)).sub (cost (11 * log 2))
  have hi := ((width_limit u c).add (cost (4 * log 2))).mul_const (rate / log 2)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  rw [← le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2)), mul_div_assoc]
  apply le_of_tendsto_of_tendsto lo hi
  filter_upwards [ok, eventually_gt_atTop 0] with n hn hn'
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn'
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hpos] at hn
  have hh := finite_bound (c := c) (fun i => h i.2) (rigid n) hn.le
  convert div_le_div_of_nonneg_right hh hpos.le using 1 <;> ring

/-- Direct comparison with a numerical target. -/
theorem compare_rate (h : Colored u c) (rigid : ∀ n, Rigid (rep n u))
    (budget : A u < 3 * D u c) (d : 0 < D u c) {r : ℝ} (hr : 0 < r)
    (compare : D u c * log r < L u * log 2) : r < exp rate := by
  rw [← log_lt_log_iff hr (exp_pos _), log_exp]
  exact lt_of_mul_lt_mul_left (compare.trans_le (entropy_bound u c h rigid budget)) d.le

end F2Corners
