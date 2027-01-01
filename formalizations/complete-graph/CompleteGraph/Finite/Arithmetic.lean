module

public import CompleteGraph.Finite.Tables

@[expose] public section

/-!
# Interpreting a finite ticket and bill over the reals

The factor charged to a marked color is the exponential of its
tabulated log price. Only one direction of each rounding error enters.
-/

noncomputable section
namespace Shannon.Complete.FiniteColumns
open Trial Arms.Numeric Finset Real
open Trial.Table (total total_eq sumN_eq)

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]
theorem grid_pos : 0 < (grid:ℝ) := by norm_num [grid]
theorem trials_pos : 0 < (denTrials:ℝ) := by norm_num [denTrials]
theorem output_pos : 0 < (output:ℝ) := by norm_num [output]

variable {s n : ℕ} {P : Palette n s} {A B C : Bill s} {d : Deck s} {f : Side s}

abbrev Index (d : Deck s) := Fin d.length

def mix (d : Deck s) (j : Index d) : ℝ := ((d.get j).mass:ℝ)/denTrials

def draw (d : Deck s) (f : Side s) (j : Index d) := f (d.get j)

def share (B : Bill s) : ℝ := (B.share:ℝ)/unit

lemma share_nn (B : Bill s) : 0 ≤ share B := div_nonneg (by positivity) unit_pos.le

lemma mix_nn (d : Deck s) (j : Index d) : 0 ≤ mix d j :=
  div_nonneg (by positivity) trials_pos.le

lemma mix_sum (h : total d Ticket.mass = denTrials) : ∑ j, mix d j = 1 := by
  unfold mix
  rw [← sum_div,← Nat.cast_sum,← total_eq d Ticket.mass,h,div_self trials_pos.ne']

def model (P : Palette n s) (B : Bill s) : Model n (Fin s) where
  base := P.base
  weight i := (B.amounts i:ℝ)/grid
  nn _ := div_nonneg (by positivity) grid_pos.le
  factor i c := exp (asReal (logFactor B i c))
  pos _ _ := exp_pos _

lemma active_card (v : Painting n) : (active v).card = n - count v 0 := by
  rw [count_eq,active,← Fintype.card_subtype,Fintype.card_subtype_compl,Fintype.card_fin]

def price (h : Affordable P B) : Price where
  val := (B.price:ℝ)/unit
  pos := div_pos (Nat.cast_pos.mpr h.1) unit_pos
  small := (div_le_one unit_pos).mpr (by exact_mod_cast h.2.1)

lemma budget (h : Affordable P B) :
    ∑ i, (model P B).weight i * cost (price h).val (P.long i) (P.base i) ≤ 1 := by
  have ug := unit_pos
  have gp := grid_pos
  have e (i) : (model P B).weight i * cost (price h).val (P.long i) (P.base i)
      = (paid P B i:ℝ)/(grid*unit:ℝ) := by
    simp only [model,cost,price,paid,active_card,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h.2.1]
    field_simp
  simp_rw [e]
  rw [← sum_div,← Nat.cast_sum,← sumN_eq,div_le_one (by positivity)]
  exact_mod_cast h.2.2.2.2

lemma estimate (h : Affordable P B) (w : ℕ) (hw : B.share * B.expense ≤ w) :
    -((w:ℝ)/(unit*scale:ℝ)) ≤ share B * log (price h).val := by
  have h₁ := unit_pos
  have h₂ := den_pos
  have h₃ := scale_pos
  have h₄ := (price h).pos
  have h₅ : 1 ≤ (price h).val * exp (asReal B.expense) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_bounds _ h.2.2.1).1 h₄.le)
    change 1 ≤ (B.price:ℝ)/unit * _
    rw [div_mul_div_comm,one_le_div (by positivity)]
    exact_mod_cast h.2.2.2.1
  have hl := log_nonneg h₅
  rw [log_mul h₄.ne' (exp_pos _).ne',log_exp] at hl
  have g := mul_le_mul_of_nonneg_left (neg_le_iff_add_nonneg.mpr hl) (share_nn B)
  refine le_trans ?_ g
  unfold share asReal
  rw [mul_neg,neg_le_neg_iff,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)

lemma marked_sum (d : Deck s) (f : Side s) (B : Bill s) (i : Fin s) (c : Color) :
    ∑ j, (if ((draw d f j).shape,(draw d f j).mark) = (i,c) then
      mix d j / (model P B).factor (draw d f j).shape (draw d f j).mark else 0) =
      (markMass d f i c:ℝ)/denTrials / (model P B).factor i c := by
  rw [markMass,total_eq,Nat.cast_sum,sum_div,sum_div]
  apply sum_congr rfl
  intro j _
  simp only [draw,mix,Prod.mk.injEq]
  split
  next h => rw [h.1,h.2]
  next => simp

lemma marked [NeZero n] (h : Balanced P d f B) :
    Marked (model P B) (mix d) (draw d f) := by
  apply of_point
  rintro ⟨i,c⟩
  rw [marked_sum]
  have hp := trials_pos
  have hg := grid_pos
  have hd := den_pos
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have pos := (model P B).pos i c
  obtain ⟨hscale,hpaid⟩ := h i c
  rw [div_le_div_iff₀ pos hn]
  change _ ≤ (B.amounts i:ℝ)/grid * (count (P.base i) c:ℝ) * exp _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_bounds _ hscale).1 (by positivity))
  field_simp
  have he : (n:ℝ)*den*grid*markMass d f i c ≤ (denTrials:ℝ)*B.amounts i *
      count (P.base i) c*lo (logFactor B i c) := by exact_mod_cast hpaid
  linarith only [he]

lemma log_mean (P : Palette n s) (d : Deck s) (f : Side s) (B : Bill s) :
    ∑ j, mix d j * log ((model P B).factor (draw d f j).shape (draw d f j).mark)
      = (logTotal d f B:ℝ)/(denTrials*scale:ℝ) := by
  simp only [model,draw,log_exp,asReal,mix,logTotal,total_eq,Nat.cast_sum,Nat.cast_mul,
    div_mul_div_comm,sum_div]

end Shannon.Complete.FiniteColumns
