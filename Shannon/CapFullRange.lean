module

public import Shannon.CapFullBounds
public import Shannon.CapFullWire

@[expose] public section

/-!
# Global names and interval charges for the twelve-price ledger

A small payment for a lower or upper endpoint may cancel the residual
coefficient of an auxiliary scalar. Endpoints are proved against actual
prices, independently of the sign and magnitude of the payment.
-/
noncomputable section
namespace Shannon.CapFull
open Tensor (Global)
open Target Target.Nested Ledger

variable (V : Global cap) {k η : ℝ}

def scalar (k η : ℝ) : ℕ → ℝ
  | 0 => u V
  | 1 => vP V
  | 2 => zP V
  | 3 => vM V
  | 4 => zM V
  | 5 => y V
  | 6 => r V
  | 7 => E V
  | 8 => f V
  | 9 => η
  | 10 => k
  | 11 => H V k
  | 12 => M V k
  | 13 => a V k
  | 14 => I V k
  | 15 => i V k
  | 16 => T V k
  | 17 => t V k
  | 18 => W V k
  | 19 => s V k
  | 20 => B V k
  | 21 => b V k
  | 22 => C V k
  | 23 => c V k
  | 24 => CapFull.D V k
  | 25 => d V k
  | 26 => U6 V k
  | 27 => v6 V k
  | 28 => U7 V k
  | 29 => v7 V k
  | 30 => U8 V k
  | 31 => v8 V k
  | 32 => U9 V k
  | 33 => v9 V k
  | _ => 1

def price (k η : ℝ) (j : ℕ) := rightBound (scalar V k η j)

def Within (p : ℕ × ℕ × ℕ) (x : ℝ) : Prop :=
  let a := p.1
  let b := p.2.1
  let d := p.2.2
  0 < a ∧ 0 < b ∧ 0 < d ∧ 0.01 ≤ (a:ℝ)/d ∧ (b:ℝ)/d ≤ 10^8 ∧
    (a:ℝ)/d ≤ x ∧ x ≤ (b:ℝ)/d

variable (hk : k ∈ Set.Icc (0.0956:ℝ) 0.25) (he : η ∈ Set.Icc (0.35:ℝ) 1)
    (hi : capacity C3 ≤ 2.24222)
include hk he hi

omit hk he hi in
private lemma within_of {p : ℕ × ℕ × ℕ} {x l u : ℝ} (h : l ≤ x ∧ x ≤ u)
    (h₀ : let (a,b,d) := p
          0 < a ∧ 0 < b ∧ 0 < d ∧ 0.01 ≤ (a:ℝ)/d ∧ (b:ℝ)/d ≤ 10^8 ∧
            (a:ℝ)/d ≤ l ∧ u ≤ (b:ℝ)/d) : Within p x := by
  obtain ⟨a,b,d⟩ := p
  obtain ⟨ha,hb,hd,h₁,h₂,hl,hu⟩ := h₀
  exact ⟨ha,hb,hd,h₁,h₂,hl.trans h.1,h.2.trans hu⟩

set_option maxHeartbeats 1800000 in
theorem within : ∀ j, Within (box j) (scalar V k η j)
  | 0 => within_of (ordinary_bounds V) (by norm_num [box])
  | 1 => within_of (vP_bounds V) (by norm_num [box])
  | 2 => within_of (zP_bounds V) (by norm_num [box])
  | 3 => within_of (vM_bounds V) (by norm_num [box])
  | 4 => within_of (zM_bounds V) (by norm_num [box])
  | 5 => within_of (y_bounds V) (by norm_num [box])
  | 6 => within_of (r_bounds V) (by norm_num [box])
  | 7 => within_of (E_bounds V) (by norm_num [box])
  | 8 => within_of (f_bounds V) (by norm_num [box])
  | 9 => within_of he (by norm_num [box])
  | 10 => within_of hk (by norm_num [box])
  | 11 => within_of (H_bounds V hk hi) (by norm_num [box])
  | 12 => within_of (M_bounds V hk hi) (by norm_num [box])
  | 13 => within_of (a_bounds V hk hi) (by norm_num [box])
  | 14 => within_of (I_bounds V hk hi) (by norm_num [box])
  | 15 => within_of (i_bounds V hk hi) (by norm_num [box])
  | 16 => within_of (T_bounds V hk hi) (by norm_num [box])
  | 17 => within_of (t_bounds V hk hi) (by norm_num [box])
  | 18 => within_of (W_bounds V hk hi) (by norm_num [box])
  | 19 => within_of (s_bounds V hk hi) (by norm_num [box])
  | 20 => within_of (B_bounds V hk hi) (by norm_num [box])
  | 21 => within_of (b_bounds V hk hi) (by norm_num [box])
  | 22 => within_of (C_bounds V hk hi) (by norm_num [box])
  | 23 => within_of (c_bounds V hk hi) (by norm_num [box])
  | 24 => within_of (D_bounds V hk hi) (by norm_num [box])
  | 25 => within_of (d_bounds V hk hi) (by norm_num [box])
  | 26 => within_of (U6_bounds V hk hi) (by norm_num [box])
  | 27 => within_of (v6_bounds V hk hi) (by norm_num [box])
  | 28 => within_of (U7_bounds V hk hi) (by norm_num [box])
  | 29 => within_of (v7_bounds V hk hi) (by norm_num [box])
  | 30 => within_of (U8_bounds V hk hi) (by norm_num [box])
  | 31 => within_of (v8_bounds V hk hi) (by norm_num [box])
  | 32 => within_of (U9_bounds V hk hi) (by norm_num [box])
  | 33 => within_of (v9_bounds V hk hi) (by norm_num [box])
  | j+34 => by
    have l : ¬ j + 34 < 26 := by omega
    change Within (if j+34 < 26 then (1,10^5,1) else (1,10^8,1)) 1
    norm_num [l,Within]

end Shannon.CapFull
