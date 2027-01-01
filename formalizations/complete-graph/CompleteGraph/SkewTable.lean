module

public import CompleteGraph.CubeLaw

@[expose] public section

/-!
# The second choice of multiplicities

Keep the column tests and the ordinary color counts. Change the
probabilities and the prices, so the short slots can use u/n while
the long slot uses v/n. At the limiting exponents (1,1) the moment
can be checked by rational arithmetic.
-/

namespace Shannon.Complete.Trial.Table.Skew

def reweight (d : Deck) (w : List ℕ) := d.zipWith (fun t m => { t with mass := m }) w

theorem preserve {P : Profiles} {d : Deck} (h : d.all (fun t => decide (Good P t)) = true)
    (w : List ℕ) : (reweight d w).all (fun t => decide (Good P t)) = true := by
  induction d generalizing w with
  | nil => simp [reweight]
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    cases w with
    | nil => simp [reweight]
    | cons m w =>
      rw [reweight,List.zipWith_cons_cons,List.all_cons,Bool.and_eq_true]
      exact ⟨h.1,ih h.2 w⟩

def Arithmetic (P : Profiles) (d : Deck) :=
  total d Ticket.mass = den ∧
  H P false * 30 * 10^8 + U P false * 112497334 ≤ 30 * scale * 10^8 ∧
  H P true * 60 + U P true * 3 ≤ 60 * scale ∧
  total d (term P)^3 * 10^40 * 2 <
    (den * scale^3)^3 * 4185273884^3 * 112497334^2 * 3

instance (P : Profiles) (d : Deck) : Decidable (Arithmetic P d) := by
  unfold Arithmetic
  infer_instance

structure Checked (P : Profiles) (d : Deck) : Prop where
  counts : Counts P
  rows : d.all (fun t => decide (Good P t)) = true
  left : Balance P d Ticket.a false
  middle : Balance P d Ticket.b false
  right : Balance P d Ticket.c true
  arithmetic : Arithmetic P d

noncomputable section
open Finset

def u : ℝ := 1.12497334
def v : ℝ := 1.5

variable {P : Profiles} {d : Deck}

lemma sum_eq (h : Checked P d) : ∑ i, mix d i = 1 := by
  unfold mix
  rw [← sum_div,← Nat.cast_sum,← total_eq d Ticket.mass,h.arithmetic.1,div_self den_pos.ne']

lemma valid (h : Checked P d) (i : Index d) : Good P (d.get i) :=
  of_decide_eq_true (List.all_eq_true.mp h.rows _ (List.get_mem _ _))

lemma costs (h : Checked P d) (b : Bool) :
    height (law h.counts b) long + density (law h.counts b) * (if b then v else u) ≤ 1 := by
  rw [height_eq,density_eq]
  have hs := scale_pos
  cases b
  · have e : (H P false:ℝ) * 30 * 10^8 + (U P false:ℝ) * 112497334 ≤ 30 * (scale:ℝ) * 10^8 :=
      by exact_mod_cast h.arithmetic.2.1
    simp only [Bool.false_eq_true,ite_false,u]
    field_simp
    linarith only [e]
  · have e : (H P true:ℝ) * 60 + (U P true:ℝ) * 3 ≤ 60 * (scale:ℝ) :=
      by exact_mod_cast h.arithmetic.2.2.1
    simp only [ite_true,v]
    field_simp
    linarith only [e]

def M (P : Profiles) (d : Deck) (a b : ℝ) :=
  let f := fun z : Lane Shape => (charge P z.shape z.mark:ℝ) / scale
  ∑ i : Index d, mix d i * (f (d.get i).a ^ a * f (d.get i).b ^ a * f (d.get i).c ^ b)

lemma M_eq (P : Profiles) (d : Deck) :
    M P d 1 1 = (total d (term P) : ℝ) / (den * (scale:ℝ)^3) := by
  rw [total_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [mix,term,Nat.cast_mul,Real.rpow_one]
  ring

theorem moment_check (h : Checked P d) : M P d 1 1 ^ 3 < 41.85273884^3*u^2*v := by
  have he : (total d (term P):ℝ)^3 * 10^40 * 2 <
      ((den:ℝ) * (scale:ℝ)^3)^3 * 4185273884^3 * 112497334^2 * 3 :=
    by exact_mod_cast h.arithmetic.2.2.2
  rw [M_eq,div_pow,div_lt_iff₀ (pow_pos (mul_pos den_pos (pow_pos scale_pos _)) _)]
  unfold u v
  linarith only [he]

end
end Shannon.Complete.Trial.Table.Skew
