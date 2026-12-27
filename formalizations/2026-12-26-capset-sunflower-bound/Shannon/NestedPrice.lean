module

public import Shannon.Target

@[expose] public section

/-!
# The three ternary weights for the nested marked arm
-/

noncomputable section
namespace Shannon.Target.Nested
open Tensor

variable (V : Global cap)

def r := K V (1/2) (1/2) (1/24)
def E := 48 + 48 * r V
def f := K V (E V/2) (E V/2) 6
def vP := 64 + f V
def vM (_V : Global cap) : ℝ := 160
def zP := S V (u V) (vP V)
def zM := S V (u V) (vM V)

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

theorem half_eq : E V / 2 = 24 + K V 12 12 1 := by
  have h : 24 * r V = K V 12 12 1 := by
    rw [r, K, K, ← ternary.scale V _ (by norm_num : (0:ℝ) ≤ 24)]
    congr 1
    funext i
    fin_cases i <;> norm_num
  rw [E,← h]
  ring

end Shannon.Target.Nested
