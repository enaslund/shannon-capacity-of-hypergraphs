module

public import CompleteGraph.Explicit.Formula
public import CompleteGraph.Arms.Exponential

@[expose] public section

/-!
# Integer certificates for the parameters of the log formula
-/

namespace Shannon.Complete.Trial.Table.Explicit
open Finset Real
open Arms.Numeric (asReal exp_bounds)

def Budgets (P : Profiles) (u v r s : ℕ) : Prop :=
  30 * H P false * 10^8 + U P false * u ≤ 30 * scale * 10^8 ∧
  30 * H P true * 10^8 + U P true * v ≤ 30 * scale * 10^8 ∧
  U P false * r * u ≤ (30 * H P false * u + 30 * scale * s)*10^8 ∧
  U P true * r * v + 60 * scale * s * 10^8 ≤ 30 * H P true * v * 10^8

instance (P : Profiles) (u v r s : ℕ) : Decidable (Budgets P u v r s) := by
  unfold Budgets
  infer_instance

lemma prices {P : Profiles} {u v r s : ℕ} (h : Budgets P u v r s) :
    Priced P false ((u:ℝ)/10^8) (r/10^8) (s/10^8) ∧
    Priced P true ((v:ℝ)/10^8) (r/10^8) (-2*(s/10^8)) := by
  obtain ⟨a,b,c,d⟩ := h
  have e : 30*(H P false:ℝ)*10^8 + U P false*u ≤ 30*(scale:ℝ)*10^8 := by exact_mod_cast a
  have f : 30*(H P true:ℝ)*10^8 + U P true*v ≤ 30*(scale:ℝ)*10^8 := by exact_mod_cast b
  have g : (U P false:ℝ)*r*u ≤ (30*(H P false:ℝ)*u + 30*(scale:ℝ)*s)*10^8 :=
    by exact_mod_cast c
  have i : (U P true:ℝ)*r*v + 60*(scale:ℝ)*s*10^8 ≤ 30*(H P true:ℝ)*v*10^8 :=
    by exact_mod_cast d
  have := scale_pos
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals field_simp
  · linarith only [e]
  · linarith only [g]
  · linarith only [f]
  · linarith only [i]

abbrev Logs := Shape → ℕ

def readLog (L : Logs) (s : Shape) (c : Color) := (L s >>> (64*c.val)) % 2^64

def GoodLogs (P : Profiles) (L : Logs) : Prop := ∀ s c,
  readLog L s c ≤ 4*Arms.Numeric.scale ∧
  charge P s c * Arms.Numeric.den ≤ Arms.Numeric.lo (readLog L s c) * scale

instance (P : Profiles) (L : Logs) : Decidable (GoodLogs P L) := by
  unfold GoodLogs
  infer_instance

def bill (d : Deck) (L : Logs) (f : Side) :=
  total d fun t => t.mass * readLog L (f t).shape (f t).mark

variable {P : Profiles} {d : Deck} {L : Logs}

lemma fee_bound (h : GoodLogs P L) (f : Side) :
    expected P d f ≤ (bill d L f:ℝ)/(den * (Arms.Numeric.scale:ℝ)) := by
  have e (s c) : log ((charge P s c:ℝ)/scale) ≤ asReal (readLog L s c) := by
    rw [log_le_iff_le_exp (div_pos (charge_pos _ _ _) scale_pos)]
    refine le_trans ?_ (exp_bounds _ (h s c).1).1
    rw [div_le_div_iff₀ scale_pos Arms.Numeric.den_pos]
    exact_mod_cast (h s c).2
  rw [bill,total_eq,Nat.cast_sum,sum_div]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (e _ _) (mix_nn _)).trans_eq ?_
  rw [mix,asReal,div_mul_div_comm,Nat.cast_mul]

lemma short_fee (h : GoodLogs P L) (p : ℕ)
    (e : bill d L Ticket.a + bill d L Ticket.b ≤ den*p) :
    expected P d Ticket.a + expected P d Ticket.b ≤ asReal p := by
  refine (add_le_add (fee_bound h _) (fee_bound h _)).trans ?_
  rw [← add_div,← Nat.cast_add,asReal,div_le_div_iff₀
    (mul_pos den_pos Arms.Numeric.scale_pos) Arms.Numeric.scale_pos]
  rw [← mul_assoc,mul_comm (p:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) Arms.Numeric.scale_pos.le

lemma long_fee (h : GoodLogs P L) (q : ℕ) (e : bill d L Ticket.c ≤ den*q) :
    expected P d Ticket.c ≤ asReal q := by
  refine (fee_bound h _).trans ?_
  rw [asReal,div_le_div_iff₀ (mul_pos den_pos Arms.Numeric.scale_pos) Arms.Numeric.scale_pos,
    ← mul_assoc,mul_comm (q:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) Arms.Numeric.scale_pos.le

lemma lower_log (u X : ℕ) (h : X ≤ 4*Arms.Numeric.scale ∧
    Arms.Numeric.hi X * 10^8 ≤ u * Arms.Numeric.den) :
    asReal X ≤ log ((u:ℝ)/10^8) := by
  have e : exp (asReal X) ≤ (u:ℝ)/10^8 := by
    refine (exp_bounds X h.1).2.trans ?_
    rw [div_le_div_iff₀ Arms.Numeric.den_pos (by norm_num : (0:ℝ) < 10^8)]
    exact_mod_cast h.2
  simpa using log_le_log (exp_pos _) e

lemma upper_exp {a A : ℝ} (x y : ℕ)
    (h : x ≤ 4*Arms.Numeric.scale ∧ Arms.Numeric.hi x * 10^12 < y * Arms.Numeric.den)
    (e : a ≤ asReal x) (g : (y:ℝ)/10^12 ≤ A) : exp a < A := by
  refine ((exp_le_exp.mpr e).trans (exp_bounds x h.1).2).trans_lt (lt_of_lt_of_le ?_ g)
  rw [div_lt_div_iff₀ Arms.Numeric.den_pos (by norm_num : (0:ℝ) < 10^12)]
  exact_mod_cast h.2

end Shannon.Complete.Trial.Table.Explicit
