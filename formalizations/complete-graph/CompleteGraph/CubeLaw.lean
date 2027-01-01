module

public import CompleteGraph.CubeTable

@[expose] public section

/-!
# From the integer table to real marginal inequalities
-/

noncomputable section
namespace Shannon.Complete.Trial.Table
open Finset

variable {P : Profiles} {d : Deck}

lemma count_sum (h : Counts P) (s : Shape) : ∑ c, count P s c = 30 := by
  rw [← sumN_eq]
  exact h s

lemma count_le (h : Counts P) (s : Shape) (c : Color) : count P s c ≤ 30 := by
  rw [← count_sum h s]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)

lemma scale_pos : (0:ℝ) < scale := by norm_num [scale]
lemma den_pos : (0:ℝ) < den := by norm_num [den]
lemma charge_pos (P : Profiles) (s : Shape) (c : Color) : (0:ℝ) < charge P s c :=
  Nat.cast_pos.mpr (Nat.succ_pos _)

def law (h : Counts P) (b : Bool) : Law Shape where
  freq s c := (count P s c:ℝ)/30
  nn _ _ := by positivity
  total s := by rw [← sum_div, ← Nat.cast_sum, count_sum h]; norm_num
  factor s c := (charge P s c:ℝ)/scale
  pos _ _ := div_pos (charge_pos _ _ _) scale_pos
  weight s := (amount P b s:ℝ)/scale
  nonneg _ := div_nonneg (Nat.cast_nonneg _) scale_pos.le

abbrev Index (d : Deck) := Fin d.length

def mix (d : Deck) (i : Index d) := ((d.get i).mass:ℝ) / den

lemma mix_nn (i : Index d) : 0 ≤ mix d i := div_nonneg (Nat.cast_nonneg _) den_pos.le

lemma mix_sum (h : Arithmetic P d) : ∑ i, mix d i = 1 := by
  unfold mix
  rw [← sum_div,← Nat.cast_sum,← total_eq d Ticket.mass,h.1,div_self den_pos.ne']

def draw (d : Deck) (f : Side) : Draw (Index d) Shape where
  shape i := (f (d.get i)).shape
  mark i := (f (d.get i)).mark
  row i := (f (d.get i)).row

lemma ordinary (h : Counts P) (b : Bool) (f : Side)
    (hf : ∀ i : Index d, Histogram P (f (d.get i))) :
    (draw d f).Ordinary (law h b) := by
  intro i
  apply of_point
  intro c
  have he := hf i c
  rw [sumN_eq] at he
  change (∑ j : Row, if (f (d.get i)).row j = c then (1:ℝ)/30 else 0)
    ≤ (count P (f (d.get i)).shape c:ℝ)/30
  rw [← he,Nat.cast_sum,sum_div]
  refine sum_le_sum fun j _ => ?_
  split <;> simp

lemma marked (h : Counts P) (b : Bool) (f : Side) (hf : Balance P d f b) :
    (draw d f).Marked (law h b) (mix d) := by
  apply of_point
  rintro ⟨s,c⟩
  have step (i : Index d) :
      (if ((draw d f).shape i,(draw d f).mark i) = (s,c) then
        mix d i / (law h b).factor ((draw d f).shape i) ((draw d f).mark i) else 0) =
      ((↑(if (f (d.get i)).shape = s ∧ (f (d.get i)).mark = c
        then (d.get i).mass else 0) : ℝ) / den) / ((charge P s c : ℝ)/scale) := by
    simp only [draw,mix,law,Prod.mk.injEq]
    split
    · next e => rw [e.1,e.2]
    · simp
  simp_rw [step]
  rw [← sum_div,← sum_div,← Nat.cast_sum]
  have he : (30:ℝ)*scale^2*markMass d f s c ≤
      den*(amount P b s:ℝ)*count P s c*charge P s c := by exact_mod_cast hf s c
  unfold markMass at he
  rw [total_eq] at he
  change _ ≤ ((amount P b s:ℝ)/scale)*((count P s c:ℝ)/30)
  have hs := scale_pos
  have hd := den_pos
  have hp := charge_pos P s c
  field_simp
  linarith only [he]

lemma height_eq (h : Counts P) (b : Bool) :
    height (law h b) long = (H P b:ℝ)/scale := by
  unfold height H
  rw [sumN_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun s _ => ?_
  simp [law,div_mul_eq_mul_div]

lemma density_eq (h : Counts P) (b : Bool) :
    density (law h b) = (U P b:ℝ)/(30*scale) := by
  unfold density U
  rw [sumN_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun s _ => ?_
  simp only [law,Nat.cast_mul,Nat.cast_sub (count_le h _ _)]
  push_cast
  ring

lemma valid_at (h : Checked P d) (i : Index d) : Good P (d.get i) :=
  of_decide_eq_true (List.all_eq_true.mp h.rows _ (List.get_mem _ _))

end Shannon.Complete.Trial.Table
