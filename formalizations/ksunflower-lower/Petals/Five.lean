module

public import Petals.Tables
public import Petals.Walk

/-! # The five-petal lower bound from an integer subeigenvector -/

@[expose] public section
namespace Shannon.Petals.Five

def v : State → ℕ := ![5000,2757,2114]
def growth : ℕ := 46960000000

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem nodupA : routesA.Nodup := by decide +kernel
private theorem nodupB : routesB.Nodup := by decide +kernel

theorem subeigen : ∀ a, growth * v a ≤ act routesA (act routesB v) a := by decide +kernel

lemma periods (N : ℕ) :
    ∃ C : Suffix first (5*N+1), ∀ a, growth^N * v a ≤ 5000 * C.count a := by
  induction N with
  | zero =>
    refine ⟨Suffix.terminal first,fun a => ?_⟩
    rw [Suffix.count_terminal]
    fin_cases a <;> decide
  | succ N ih =>
    obtain ⟨C,h⟩ := ih
    rw [show 5*(N+1)+1 = 3+(2+(5*N+1)) by omega]
    refine ⟨(C.prepend routesB checkB).prepend routesA checkA,fun a => ?_⟩
    have ha := act_mono routesA (act_mono routesB h) a
    change act routesA (act routesB (fun i => growth^N * v i)) a ≤
      act routesA (act routesB (fun i => 5000 * C.count i)) a at ha
    have liftB (b) (w : State → ℕ) : act routesB (fun i => b * w i) =
        fun j => b * act routesB w j := funext (act_mul routesB b w)
    rw [liftB, liftB, act_mul,act_mul] at ha
    have h₁ : (C.prepend routesB checkB).count = act routesB C.count :=
      funext (C.count_prepend routesB checkB nodupB)
    rw [Suffix.count_prepend _ _ _ nodupA,h₁,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (subeigen a)).trans ha

theorem rate : (growth : ℝ) ≤ thetaSF 5 ^ 45 := by
  have ht := theta_pos 5
  apply exponential_le (C := thetaSF 5 ^ 9) (by positivity) (by positivity)
  intro N _
  obtain ⟨C,h⟩ := periods N
  have hn : growth^N ≤ C.count 0 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5000)
    rw [Nat.mul_comm]
    exact h 0
  have hh := C.capacity_bound (by omega) 0 (by decide)
  rw [show (5*N+1)*9 = 9+45*N by omega, pow_add,pow_mul] at hh
  exact le_trans (by exact_mod_cast hn) hh

theorem lower : 1.72643 < thetaSF 5 := by
  by_contra! h
  have := rate.trans (pow_le_pow_left₀ (theta_pos 5).le h 45)
  norm_num [growth] at this

end Shannon.Petals.Five
