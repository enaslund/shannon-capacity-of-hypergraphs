module

public import CompleteGraph.Progress.Price
public import CompleteGraph.Ladder

@[expose] public section

/-!
# Integer comparisons for the pieces

The endpoints and the two slopes use denominator 10¹². The times
use twice its square, so that adjoining pieces fit exactly.
-/

namespace Shannon.Complete.Growth.Curve
open Ladder Real

def unit : ℕ := 10^12
def den : ℕ := 2*unit^2

noncomputable def coord (x : ℕ) := (x:ℝ)/unit
noncomputable def time (t : ℕ) := (t:ℝ)/den

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]
theorem den_pos : 0 < (den:ℝ) := by norm_num [den,unit]

def Paid (l : Line) (j x r : ℕ) : Prop :=
  6^j*unit^2*(l.p+l.q) + l.q*1151292546650*r ≤ (l.h*unit+l.q*(3^j*x))*r

instance (l : Line) (j x r : ℕ) : Decidable (Paid l j x r) := by
  unfold Paid; infer_instance

theorem paid {l : Line} (valid : l.Valid) {j x r : ℕ} (h : Paid l j x r) :
    1 ≤ line ((l.p:ℝ)/(l.p+l.q:ℝ)) ((l.h:ℝ)/(l.p+l.q:ℝ)) j (coord x) * coord r := by
  have hl : 0 < (l.p:ℝ)+l.q := by exact_mod_cast valid.1
  have he : (6:ℝ)^j*unit^2*(l.p+l.q:ℝ) + l.q*1151292546650*(r:ℝ) ≤
      (l.h*(unit:ℝ)+l.q*((3:ℝ)^j*x))*r := by exact_mod_cast h
  have eq : 1 - (l.p:ℝ)/(l.p+l.q:ℝ) = l.q/(l.p+l.q:ℝ) := by field_simp; ring
  have ht := mul_le_mul_of_nonneg_right LogBounds.ten.2
    (show 0 ≤ (l.q:ℝ)*r by positivity)
  unfold line coord
  rw [eq]
  have hp := unit_pos
  field_simp
  norm_num [unit] at he ⊢
  linarith only [he,ht]

def Steep (l : Line) (j x r : ℕ) : Prop :=
  3*(l.p+l.q)*6^j*unit^2 ≤ 2*l.q*3^j*x*r

instance (l : Line) (j x r : ℕ) : Decidable (Steep l j x r) := by
  unfold Steep; infer_instance

theorem steep {l : Line} (valid : l.Valid) {j x r : ℕ} (h : Steep l j x r) :
    3 ≤ 2*slope ((l.p:ℝ)/(l.p+l.q:ℝ)) j * coord x * coord r := by
  have hl : 0 < (l.p:ℝ)+l.q := by exact_mod_cast valid.1
  have he : 3*(l.p+l.q:ℝ)*6^j*(unit:ℝ)^2 ≤ 2*l.q*(3:ℝ)^j*x*r := by exact_mod_cast h
  have eq : 1 - (l.p:ℝ)/(l.p+l.q:ℝ) = l.q/(l.p+l.q:ℝ) := by field_simp; ring
  unfold slope coord
  rw [eq]
  have := unit_pos
  field_simp
  linarith only [he]

theorem slow {x r v : ℕ} (h : 3*x*r ≤ v) : 3*coord x*coord r ≤ 2*time v := by
  have he : 3*(x:ℝ)*r ≤ v := by exact_mod_cast h
  unfold coord time
  norm_num [den,unit]
  linarith only [he]

def Affordable (A B L H x y : ℕ) : Prop :=
  2*x*B*10^23 + 158496251*(H*B+2*y*10^15)*A < (L*10^8+482140779*10^15)*A*B

instance (A B L H x y : ℕ) : Decidable (Affordable A B L H x y) := by
  unfold Affordable; infer_instance

theorem affordable {A B L H x y : ℕ} (ha : 0 < A) (hb : 0 < B)
    (h : Affordable A B L H x y) :
    budget (coord A) (time B) ((L:ℝ)/10^15) ((H:ℝ)/10^15) (coord x) (time y) := by
  have he : 2*(x:ℝ)*B*10^23 + 158496251*(H*(B:ℝ)+2*y*10^15)*A <
      (L*(10:ℝ)^8+482140779*10^15)*A*B := by exact_mod_cast h
  unfold budget P coord time
  have hu := unit_pos
  have hd := den_pos
  field_simp
  linarith only [he]

theorem time_pos {t : ℕ} (h : 0 < t) : 0 < time t := div_pos (by positivity) den_pos
theorem coord_pos {x : ℕ} (h : 0 < x) : 0 < coord x := div_pos (by positivity) unit_pos

theorem coord_lt {x y : ℕ} (h : x < y) : coord x < coord y :=
  div_lt_div_of_pos_right (by exact_mod_cast h) unit_pos

theorem coord_le {x y : ℕ} (h : x ≤ y) : coord x ≤ coord y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) unit_pos.le

theorem coord_add (x y : ℕ) : coord (x+y) = coord x + coord y := by
  rw [coord,coord,coord,Nat.cast_add,add_div]

theorem time_add (x y : ℕ) : time (x+y) = time x + time y := by
  rw [time,time,time,Nat.cast_add,add_div]

theorem duration {a b u v r s : ℕ} (h : u + a*(r+s) = v + b*(r+s)) :
    time u = time v + (coord b - coord a) * (coord r + coord s) / 2 := by
  have he : (u:ℝ) + a*(r+s:ℝ) = v + b*(r+s:ℝ) := by exact_mod_cast h
  unfold time coord
  norm_num [den,unit]
  linarith only [he]

end Shannon.Complete.Growth.Curve
