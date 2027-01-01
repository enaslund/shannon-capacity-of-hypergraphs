module

public import CompleteGraph.CubeCost
public import CompleteGraph.CubeData

@[expose] public section

/-!
# A cube-root upper bound with a finite-alphabet correction

The numerical theorem uses only the checked integer deck. All ordinary
draws, including those at letters not used by the code, are accounted for.
-/

noncomputable section
namespace Shannon.Complete
namespace Trial.Table
open Finset

theorem bound {P : Profiles} {d : Deck} (h : Checked P d) {n : ℕ} (hn : 4 ≤ n) :
    k n ^ 3 ≤ slope * z / price n := by
  have : NeZero n := ⟨by omega⟩
  have ht := (price_pos hn).le
  have ht1 := (price_lt hn).le
  have oa := ordinary h.counts false Ticket.a (d := d) fun i => (valid_at h i).1
  have ob := ordinary h.counts false Ticket.b (d := d) fun i => (valid_at h i).2.1
  have oc := ordinary h.counts true Ticket.c (d := d) fun i => (valid_at h i).2.2.1
  have ma := marked h.counts false Ticket.a h.left
  have mb := marked h.counts false Ticket.b h.middle
  have mc := marked h.counts true Ticket.c h.right
  let A := build ht ht1 _ n long _ mix_nn ma oa
  let B := build ht ht1 _ n long _ mix_nn mb ob
  let C := build ht ht1 _ n long _ mix_nn mc oc
  have htst : Tests A B C (price n) := by
    rintro x ⟨i,u⟩
    exact ⟨colorTest x u ht ht1 (valid_at h i).2.2.2⟩
  have hm : moment A B C ≤ slope * z := by
    rw [moment,Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (moment_sum h)
    refine sum_congr rfl fun i _ => ?_
    change (∑ u : Fin n → Row, mix d i * joint (fun _ => uniform) u *
        ((law h.counts false).factor (d.get i).a.shape (d.get i).a.mark *
         (law h.counts false).factor (d.get i).b.shape (d.get i).b.mark *
         (law h.counts true).factor (d.get i).c.shape (d.get i).c.mark)) = _
    rw [← sum_mul,← mul_sum,joint_const,uniform_sum,one_pow,mul_one]
  exact transfer A B C (prob_nonneg mix_nn) (prob_sum (mix_sum h.arithmetic) n)
    (price_pos hn) (mul_pos (by norm_num [slope]) z_pos)
    (cost_pos h hn false) (cost_pos h hn false) (cost_pos h hn true) (cost_sum h hn)
    (build_cost ht ht1 _ n long _ mix_nn ma oa) (build_cost ht ht1 _ n long _ mix_nn mb ob)
    (build_cost ht ht1 _ n long _ mix_nn mc oc) hm htst

end Trial.Table

/-- The rank-discount estimate for all complete 3-graphs on at least four letters. -/
theorem cube_root {n : ℕ} (hn : 4 ≤ n) :
    k n ^ 3 < 42.10676814*(n:ℝ) - 103.96861125 :=
  (Trial.Table.bound Trial.Table.verified hn).trans_lt (Trial.Table.affine hn)

end Shannon.Complete
