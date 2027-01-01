module

public import CompleteGraph.Basic

@[expose] public section

/-!
# Weighted capacity, the binary transfer function, and products

For a graph with a positive weight the value at its own target is
the least exponential bound for the weights of all its codes.
-/

noncomputable section
namespace Shannon.Complete

open Tensor Target Signed Real Slopes
open scoped NNReal

/-- A weighted capacity in the same units as the unweighted capacity. -/
def theta (g : Graph) := (global_exists g).some.val g

variable {T : Graph} (V : Global T)

theorem theta_pos (g : Graph) : 0 < theta g := (global_exists g).some.pos g

theorem theta_le_of_bound (g : Graph) {a : ℝ} (ha : 0 < a)
    (h : ∀ (m : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (w : ι → Fin m → g.val.Letter),
       IsCode g.val.H w → ∑ i, ∏ j, (g.val.mass (w i j) : ℝ) ≤ a ^ m) :
    theta g ≤ a := by
  refine (global_exists g).some.closed (P := fun v => v g ≤ a) ∅
    (isClosed_le (continuous_apply _) continuous_const) ?_
  rintro v ⟨n,X,t,A,rfl,_,he⟩
  rw [he, Growth.Limit.value, A.target]
  have hF : Tensor.F (underlying X) (e t) ≤ logb 2 a := by
    apply F_le (positive X)
    intro m hm C hC
    rw [← logb_pow]
    apply logb_le_logb_of_le (by norm_num) hC
    unfold Code.mass
    simp_rw [weight_unpack]
    exact h m hm C.Index _ (unpack_isCode C)
  have hr := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hF
  rwa [rpow_logb (by norm_num) (by norm_num) ha] at hr

theorem theta_le (g : Graph) : theta g ≤ V.val g :=
  theta_le_of_bound g (V.pos g) fun _ hm _ _ w hw => V.code_bound g hm w hw

/-- The weighted sunflower capacity with weights (t,1). -/
def F (t : ℝ) := theta (Binary.sun t)

theorem F_exact (t : ℝ) : F t = S (global_exists (Binary.sun t)).some t 1 :=
  (s_eq _ _).symm

theorem F_le (t : ℝ) : F t ≤ S V t 1 := by
  rw [s_eq]
  exact theta_le V _

theorem le_F (t : ℝ) : t ≤ F t := by rw [F_exact]; exact s_left _ _ _
theorem one_le_F (t : ℝ) : 1 ≤ F t := by rw [F_exact]; exact s_right _ _ _

theorem F_one : F 1 = capacity S2 := Binary.exact_sunflower _

theorem F_mono {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b) : F a ≤ F b := by
  rw [F_exact b]
  exact (F_le _ _).trans (s_mono _ hb zero_le_one hab le_rfl)

theorem F_incr {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : F b - b ≤ F a - a := by
  let W := (global_exists (Binary.sun a)).some
  have hu : S W (b-a) 0 ≤ b-a := by
    have u := ordered.upper W (w := ![b-a,0])
      (by intro i; fin_cases i; exact sub_nonneg.mpr hab; exact le_rfl)
    simpa [S,Fin.sum_univ_two] using u
  have hd : S W b 1 ≤ S W a 1 + S W (b-a) 0 := by
    apply ordered.combine W
    · intro i
      fin_cases i
      · exact ha
      · exact zero_le_one
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr hab
      · exact le_rfl
    · intro i
      fin_cases i <;> simp
  rw [F_exact a]
  change _ ≤ S W a 1 - a
  linarith [F_le W b]

/-- Group the old alphabet against the new singleton. -/
theorem F_step (n : ℕ) [NeZero n] : F (k n) ≤ k (n+1) := by
  obtain ⟨W⟩ := global_exists (graph (n+1))
  exact (F_le W _).trans (step W)

/-- Cartesian power, retaining all vertex weights. -/
def power (g : Graph) (d : ℕ) : Graph :=
  ⟨⟨Fin d → g.val.Letter, fun x y z => ∀ i, g.val.H (x i) (y i) (z i),
    fun _ _ => g.val.diag _, fun x => ∏ j, g.val.mass (x j)⟩,
    fun _ => g.property.choose, Finset.prod_pos fun _ _ => g.property.choose_spec⟩

private def first (g : Graph) (d : ℕ) :
    Weighted.Reading (power g (d+1)).val (product (power g d) g).val where
  word x := (fun i : Fin d => x i.succ, x 0)
  projects x y z h i := Fin.cases h.2 (fun j => h.1 j) i
  weights x := by
    change (∏ i : Fin d, g.val.mass (x i.succ)) * g.val.mass (x 0) = ∏ i, g.val.mass (x i)
    rw [Fin.prod_univ_succ, mul_comm]

theorem power_le (g : Graph) (d : ℕ) : V.val (power g d) ≤ V.val g ^ d := by
  induction d with
  | zero =>
    refine (V.bounds _).2.trans ?_
    change (∑ x : Fin 0 → g.val.Letter, ((∏ j, g.val.mass (x j) : ℝ≥0) : ℝ)) ≤ _
    simp
  | succ d ih =>
    refine (V.transport _ _ (first g d)).trans ?_
    rw [V.multiply (power g d) g _ rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right ih (V.pos g).le

end Shannon.Complete
