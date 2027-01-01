module

public import CompleteGraph.Finite.Arithmetic

@[expose] public section

/-!
# Soundness of the finite-alphabet checker
-/

noncomputable section
namespace Shannon.Complete.FiniteColumns
open Trial Arms.Numeric Real

variable {s n x goal : ℕ} {P : Palette n s} {A B C : Bill s} {d : Deck s}

lemma shares (h : A.share+B.share+C.share = unit) : share A + share B + share C = 1 := by
  rw [share,share,share,← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,h,
    div_self unit_pos.ne']

def bound (A B C : Bill s) : ℝ := (overhead A B C:ℝ)/(unit*scale:ℝ)

lemma combined (h : Verified d A B C x goal) :
    share A * ((logTotal d Ticket.left A:ℝ)/(denTrials*scale:ℝ)) +
    share B * ((logTotal d Ticket.middle B:ℝ)/(denTrials*scale:ℝ)) +
    share C * ((logTotal d Ticket.right C:ℝ)/(denTrials*scale:ℝ)) +
    bound A B C ≤ asReal x := by
  have u := unit_pos
  have t := trials_pos
  have v := scale_pos
  have h₁ := h.2.2.1
  have g : (A.share:ℝ)*logTotal d Ticket.left A + (B.share:ℝ)*logTotal d Ticket.middle B +
      (C.share:ℝ)*logTotal d Ticket.right C + (denTrials:ℝ)*overhead A B C ≤
      (unit:ℝ)*denTrials*x := by
    unfold totalCharge at h₁
    exact_mod_cast h₁
  unfold share asReal bound
  field_simp
  linarith only [g]

lemma strict (h : Verified d A B C x goal) : exp (asReal x) < (goal:ℝ)/output := by
  refine (exp_bounds _ h.2.2.2.1).2.trans_lt ?_
  rw [div_lt_div_iff₀ den_pos output_pos]
  exact_mod_cast h.2.2.2.2

/-- The conclusion involves only the Shannon capacity and an exact rational. -/
theorem sound [NeZero n] (h : Checked P d A B C x goal) : k n < (goal:ℝ)/output := by
  have row (i : Index d) : Good P (d.get i) :=
    of_decide_eq_true (List.all_eq_true.mp h.rows _ (List.get_mem _ _))
  have l : Same (model P A) (draw d Ticket.left) := fun i => (row i).1
  have m : Same (model P B) (draw d Ticket.middle) := fun i => (row i).2.1
  have r : Same (model P C) (draw d Ticket.right) := fun i => (row i).2.2.1
  obtain ⟨p,q,s⟩ := h.prices
  let left := slot (price p) (model P A) P.long (draw d Ticket.left) l (marked h.first)
  let middle := slot (price q) (model P B) P.long (draw d Ticket.middle) m (marked h.second)
  let right := slot (price s) (model P C) P.long (draw d Ticket.right) r (marked h.third)
  have ca : left.cost ≤ 1 :=
    (slot_cost _ _ _ _ l (marked h.first)).trans (budget p)
  have cb : middle.cost ≤ 1 :=
    (slot_cost _ _ _ _ m (marked h.second)).trans (budget q)
  have cc : right.cost ≤ 1 :=
    (slot_cost _ _ _ _ r (marked h.third)).trans (budget s)
  refine lt_of_le_of_lt ?_ (strict h.final)
  apply capacity left middle right (T := bound A B C)
    (prob_nn (mix_nn _)) (prob_one n (mix_sum h.final.1))
    (share_nn A) (share_nn B) (share_nn C) (shares h.final.2.1) ca cb cc
  · unfold left middle right
    rw [slot_fee,slot_fee,slot_fee,log_mean,log_mean,log_mean]
    exact combined h.final
  · rintro z ⟨i,σ⟩
    have a := estimate p (overhead A B C) (le_max_of_le_left (le_max_left _ _))
    have b := estimate q (overhead A B C) (le_max_of_le_left (le_max_right _ _))
    have c := estimate s (overhead A B C) (le_max_right _ _)
    exact oriented P.long z (ord z σ) (p := price p) (q := price q) (s := price s)
      a b c ((row i).2.2.2)

end Shannon.Complete.FiniteColumns
