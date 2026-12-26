module

public import Shannon.Layer

@[expose] public section

/-!
# The three ternary weights for the nested marked arm

The two copies of the inner quotient have the same weight. Their sum E
normalizes the third exceptional letter in the mixed product.
-/

noncomputable section
namespace Shannon.Target.Nested
open Tensor

variable (V : Global cap)

def y := K V (1/2) (1/2) (1/16)
def r := K V (1/2) (1/2) (1/24)
def E := 48 + 48 * r V
def f := K V (E V/2) (E V/2) 6
def vP := 64 + f V
def vM (_V : Global cap) : ℝ := 160
def zP := S V (u V) (vP V)
def zM := S V (u V) (vM V)

theorem y_bounds : 1 ≤ y V ∧ y V ≤ 17/16 := by
  unfold y
  constructor <;> linarith [K_lower V (1/2) (1/16) (by norm_num),
    K_upper V (1/2) (1/2) (1/16) (by norm_num) (by norm_num) (by norm_num)]

theorem r_bounds : 1 ≤ r V ∧ r V ≤ 25/24 := by
  unfold r
  constructor <;> linarith [K_lower V (1/2) (1/24) (by norm_num),
    K_upper V (1/2) (1/2) (1/24) (by norm_num) (by norm_num) (by norm_num)]

theorem E_bounds : 96 ≤ E V ∧ E V ≤ 98 := by
  unfold E
  constructor <;> linarith [(r_bounds V).1,(r_bounds V).2]

theorem f_bounds : 96 ≤ f V ∧ f V ≤ 104 := by
  have h : 0 ≤ E V/2 := by linarith [(E_bounds V).1]
  unfold f
  constructor <;> linarith [(E_bounds V).1,(E_bounds V).2,
    K_lower V _ 6 h,K_upper V _ _ 6 h h (by norm_num)]

theorem vP_bounds : 160 ≤ vP V ∧ vP V ≤ 168 := by
  unfold vP
  constructor <;> linarith [(f_bounds V).1,(f_bounds V).2]

theorem vM_bounds : 160 ≤ vM V ∧ vM V ≤ 160 := ⟨le_rfl,le_rfl⟩

private theorem arm_bounds {v t : ℝ} (hv : 0 ≤ v) (ht : v ≤ t) :
    192 ≤ S V (u V) v ∧ S V (u V) v ≤ 200 + t := by
  have hu : 0 ≤ u V := by linarith [(ordinary_bounds V).1]
  refine ⟨(ordinary_bounds V).1.trans (ordered.lower V ![u V,v] 0), ?_⟩
  apply (ordered.upper V (w := ![u V,v]) (by intro i; fin_cases i <;> assumption)).trans
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact add_le_add (ordinary_bounds V).2 ht

theorem zP_bounds : 192 ≤ zP V ∧ zP V ≤ 368 := by
  have t := arm_bounds V (by linarith [(vP_bounds V).1]) (vP_bounds V).2
  norm_num at t
  exact t

theorem zM_bounds : 192 ≤ zM V ∧ zM V ≤ 360 := by
  have t := arm_bounds V (by linarith [(vM_bounds V).1]) (vM_bounds V).2
  norm_num at t
  exact t

theorem u_eq : u V = 64 + 128 * y V := by
  rw [u, y, K, K, ← ternary.scale V _ (by norm_num : (0:ℝ) ≤ 128)]
  congr 2
  funext i
  fin_cases i <;> norm_num

theorem half_eq : E V / 2 = 24 + K V 12 12 1 := by
  have h : 24 * r V = K V 12 12 1 := by
    rw [r, K, K, ← ternary.scale V _ (by norm_num : (0:ℝ) ≤ 24)]
    congr 1
    funext i
    fin_cases i <;> norm_num
  rw [E,← h]
  ring

theorem f_eq : f V = E V * K V (1/2) (1/2) (6 / E V) := by
  have h : 0 < E V := by linarith [(E_bounds V).1]
  rw [f, K, K, ← ternary.scale V _ h.le]
  congr 1
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h.ne'] <;> ring

/-- A single fraction in the one-exception bound controls all three weights. -/
theorem mixed {η : ℝ} (H : ∀ {m : ℕ} (ρ : Fin m → ℝ), (∀ i, 0 ≤ ρ i) →
    capacity C3 / 3 * S V (η * ∑ i, ρ i) 1 ≤ ∏ i, K V (1/2) (1/2) (ρ i))
    (j k n : ℕ) :
    E V ^ n * (capacity C3 / 3) * S V (η * ((j:ℝ)/16 + (k:ℝ)/24 + 6*(n:ℝ)/ E V)) 1 ≤
      y V ^ j * r V ^ k * f V ^ n := by
  have hE : 0 < E V := by linarith [(E_bounds V).1]
  let ρ : Fin (j+k+n) → ℝ := Fin.addCases
    (Fin.addCases (fun _ : Fin j => (1:ℝ)/16) (fun _ : Fin k => (1:ℝ)/24))
    (fun _ : Fin n => 6/E V)
  have hρ : ∀ i, 0 ≤ ρ i := by
    intro i
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> norm_num [ρ]
    | right i => simp only [ρ, Fin.addCases_right]; positivity
  have h := H ρ hρ
  rw [Fin.sum_univ_add, Fin.prod_univ_add, Fin.sum_univ_add, Fin.prod_univ_add] at h
  simp only [ρ, Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.prod_const] at h
  rw [show (j:ℝ)*(1/16) + (k:ℝ)*(1/24) + (n:ℝ)*(6/E V) =
    (j:ℝ)/16 + (k:ℝ)/24 + 6*(n:ℝ)/E V by ring] at h
  rw [mul_assoc, f_eq, mul_pow, y, r]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hE.le n)).trans_eq (by ring)

theorem mixed_flags {g : ℝ} (hg : 0 ≤ g) (H : Layer.FlagBound V g) (j k n : ℕ) :
    E V ^ n * (capacity C3 / 3) * S V (7*g/8 * ((j:ℝ)/16 + (k:ℝ)/24 + 6*(n:ℝ)/ E V)) 1 ≤
      y V ^ j * r V ^ k * f V ^ n :=
  mixed V (fun ρ hρ => Layer.unequal V hg H ρ hρ) j k n

end Shannon.Target.Nested
