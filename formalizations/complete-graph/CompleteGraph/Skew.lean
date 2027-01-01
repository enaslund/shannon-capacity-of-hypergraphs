module

public import CompleteGraph.SkewPrices

@[expose] public section

/-!
# Bounding the capacity with unequal slots

Each individual reference cost is at most one. The likelihood moment
now involves powers of the three factors. All sums are finite.
-/

noncomputable section
namespace Shannon.Complete.Trial.Table.Skew
open Finset Real

variable {P : Profiles} {d : Deck}

theorem estimate (h : Checked P d) {n : ℕ} (hn : 4 ≤ n) :
    k n ^ 3 ≤ M P d (shortPower n) (longPower n) / ((u/n)^shortPower n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hu,hu',hv,hv'⟩ := prices hn
  obtain ⟨ha,hb,hab,he⟩ := equalized hn
  have oa := ordinary h.counts false Ticket.a (d := d) fun i => (valid h i).1
  have ob := ordinary h.counts false Ticket.b (d := d) fun i => (valid h i).2.1
  have oc := ordinary h.counts true Ticket.c (d := d) fun i => (valid h i).2.2.1
  have ma := marked h.counts false Ticket.a h.left
  have mb := marked h.counts false Ticket.b h.middle
  have mc := marked h.counts true Ticket.c h.right
  let A := build hu.le hu'.le _ n long _ mix_nn ma oa
  let B := build hu.le hu'.le _ n long _ mix_nn mb ob
  let C := build hv.le hv'.le _ n long _ mix_nn mc oc
  have htst : LocalTests A B C (fun _ => (u/n)^shortPower n) (shortPower n) (longPower n) := by
    rintro x ⟨i,w⟩
    exact ⟨columnTest x w (standard hu.le hu'.le _ _) (standard hu.le hu'.le _ _)
      (standard hv.le hv'.le _ _) (valid h i).2.2.2 rfl rfl he.symm⟩
  have hm : skewMoment A B C (shortPower n) (longPower n) =
      M P d (shortPower n) (longPower n) := by
    rw [skewMoment,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    change (∑ w : Fin n → Row, mix d i * joint (fun _ => uniform) w *
        ((law h.counts false).factor (d.get i).a.shape (d.get i).a.mark ^ shortPower n *
         (law h.counts false).factor (d.get i).b.shape (d.get i).b.mark ^ shortPower n *
         (law h.counts true).factor (d.get i).c.shape (d.get i).c.mark ^ longPower n)) = _
    rw [← sum_mul,← mul_sum,joint_const,uniform_sum,one_pow,mul_one]
    rfl
  exact skew_transfer A B C (prob_nonneg mix_nn) (prob_sum (sum_eq h) n) ha hb hab
    (rpow_pos_of_pos hu _) (M_pos h _ _) zero_lt_one zero_lt_one zero_lt_one (by simp)
    ((build_cost hu.le hu'.le _ n long _ mix_nn ma oa).trans (cost_le h false hn rfl))
    ((build_cost hu.le hu'.le _ n long _ mix_nn mb ob).trans (cost_le h false hn rfl))
    ((build_cost hv.le hv'.le _ n long _ mix_nn mc oc).trans (cost_le h true hn rfl))
    hm.le htst

def root (a b : ℝ) := (u^a*u^a*v^b)^((3:ℝ)⁻¹)

theorem root_pos (a b : ℝ) : 0 < root a b := by
  have := u_pos
  have := v_pos
  unfold root; positivity

lemma multiply_out {n : ℕ} (hn : 4 ≤ n) :
    (u/n)^shortPower n * n = root (shortPower n) (longPower n) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ku := u_pos
  have kv := v_pos
  obtain ⟨_,_,hab,he⟩ := equalized hn
  have hx : ((u/n)^shortPower n * n)^3 =
      u^shortPower n*u^shortPower n*v^longPower n := by
    have h : (n:ℝ)^3 = (n:ℝ)^shortPower n * (n:ℝ)^shortPower n * (n:ℝ)^longPower n := by
      rw [← rpow_add hp,← rpow_add hp,hab]
      norm_num
    rw [mul_pow,h,show ((u/n)^shortPower n)^3 =
        (u/n)^shortPower n*(u/n)^shortPower n*(v/n)^longPower n by rw [← he]; ring,
      div_rpow ku.le hp.le,div_rpow kv.le hp.le]
    field_simp
  unfold root
  rw [← hx]
  simpa using (pow_rpow_inv_natCast (by positivity : 0 ≤ (u/n)^shortPower n * n)
    (by decide : (3:ℕ) ≠ 0)).symm

def coefficient (P : Profiles) (d : Deck) (n : ℕ) :=
  M P d (shortPower n) (longPower n) / root (shortPower n) (longPower n)

theorem construction (h : Checked P d) {n : ℕ} (hn : 4 ≤ n) :
    k n ^ 3 ≤ coefficient P d n * n := by
  refine (estimate h hn).trans_eq ?_
  rw [coefficient,← multiply_out hn]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← div_div,div_mul_cancel₀ _ hp.ne']

end Shannon.Complete.Trial.Table.Skew
