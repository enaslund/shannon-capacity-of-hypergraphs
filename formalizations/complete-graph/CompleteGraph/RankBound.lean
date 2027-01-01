module

public import CompleteGraph.Discounts
public import CompleteGraph.WeightedTransfer

@[expose] public section

/-!
# The rank-corrected capacity test

Measure the indicator prices in units of the total density. The
budget is D/T + z. A feasible price scale gives a cube-root bound
without any restriction on the ratio of the vertex weights.
-/

noncomputable section
namespace Shannon.Complete.Trial.Discount
open Table Rank Finset

variable {n : ℕ}

def expense (p : Prices n) :=
  (∑ i, p.value i) + ∑ i, c i * max (1-p.value i) 0

theorem average_sum (p : Prices n) (h : expense p ≤ D/T + z) :
    average (L false) long p + average (L false) long p + average (L true) long p ≤ 3 := by
  have e : T * expense p = average (L false) long p + average (L false) long p +
      average (L true) long p := by
    rw [expense,mul_add, mul_sum (f := fun i => c i * max (1-p.value i) 0)]
    have q (i : Fin n) : T * (c i * max (1-p.value i) 0) =
        2*(increment (L false) long i * max (1-p.value i) 0) +
          increment (L true) long i * max (1-p.value i) 0 := by
      rw [← mul_assoc,c,mul_div_cancel₀ _ T_pos.ne']
      ring
    simp_rw [q]
    rw [sum_add_distrib,← mul_sum]
    unfold average T
    ring
  rw [← e]
  refine (mul_le_mul_of_nonneg_left h T_pos.le).trans ?_
  rw [mul_add,mul_div_cancel₀ _ T_pos.ne']
  exact budget

def scaled (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Monotone w) (t : ℝ) (ht : 0 < t) :
    Prices n where
  value i := t * w i ^ 3
  nn i := mul_nonneg ht.le (pow_nonneg (hw i) _)
  mono _ _ h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw _) (hs h) _) ht.le

variable (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Monotone w)

set_option maxHeartbeats 500000 in
theorem feasible (hp : ∃ i, 0 < w i) {t : ℝ} (ht : 0 < t)
    (h : expense (scaled w hw hs t ht) ≤ D/T+z) :
    kWeighted w ^ 3 ≤ slope*z/t := by
  let p := scaled w hw hs t ht
  have hpos : 0 < ∑ i, p.value i :=
    sum_pos' (fun i _ => p.nn i) ⟨hp.choose,mem_univ _,
      mul_pos ht (pow_pos hp.choose_spec _)⟩
  have cost (b : Bool) := average_pos (L b) long p (density_pos b) hpos
  have oa := ordinary checked_counts false Ticket.a (d := deck) fun i => (valid_at verified i).1
  have ob := ordinary checked_counts false Ticket.b (d := deck) fun i => (valid_at verified i).2.1
  have oc := ordinary checked_counts true Ticket.c (d := deck) fun i => (valid_at verified i).2.2.1
  have ma := marked checked_counts false Ticket.a checked_left
  have mb := marked checked_counts false Ticket.b checked_middle
  have mc := marked checked_counts true Ticket.c checked_right
  let A := slot (L false) long p _ mix_nn ma oa
  let B := slot (L false) long p _ mix_nn mb ob
  let C := slot (L true) long p _ mix_nn mc oc
  have htst : LocalTests A B C (fun i => t*w i^3) 1 1 := by
    rintro x ⟨i,u⟩
    exact ⟨columnTest x u (question p _ _) (question p _ _) (question p _ _)
      (valid_at verified i).2.2.2 (Real.rpow_one _) (Real.rpow_one _) (Real.rpow_one _)⟩
  have hm : moment A B C ≤ slope*z := by
    rw [moment,Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (moment_sum verified)
    refine sum_congr rfl fun i _ => ?_
    change (∑ u : Fin n → Row, mix deck i * joint (fun _ => uniform) u *
        ((L false).factor (deck.get i).a.shape (deck.get i).a.mark *
         (L false).factor (deck.get i).b.shape (deck.get i).b.mark *
         (L true).factor (deck.get i).c.shape (deck.get i).c.mark)) = _
    rw [← sum_mul,← mul_sum,joint_const,uniform_sum,one_pow,mul_one]
    rfl
  exact weighted_transfer A B C w hw (prob_nonneg mix_nn) (prob_sum (mix_sum checked_arithmetic) n)
    ht (mul_pos (by norm_num [slope]) z_pos) (cost false) (cost false) (cost true) (average_sum p h)
    (slot_cost (L false) long p _ mix_nn ma oa).le
    (slot_cost (L false) long p _ mix_nn mb ob).le
    (slot_cost (L true) long p _ mix_nn mc oc).le hm htst

theorem at_scale (hp : ∃ i, 0 < w i) {r : ℝ} (hr : 0 < r)
    (h : expense (scaled w hw hs (z/r) (div_pos z_pos hr)) ≤ D/T + z) :
    kWeighted w ^ 3 ≤ slope*r := by
  refine (feasible w hw hs hp _ h).trans_eq ?_
  rw [div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _ z_pos.ne']

end Shannon.Complete.Trial.Discount
