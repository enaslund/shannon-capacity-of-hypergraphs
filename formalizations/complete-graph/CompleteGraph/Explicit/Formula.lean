module

public import CompleteGraph.Explicit.Model

@[expose] public section

/-!
# A closed expression for a finite alphabet

Write m = n − r. At prices u/m and v/m use lower logarithms X and Y
of the numerators. The shares (1−δ)/3, (1−δ)/3, (1+2δ)/3 equalize
the resulting guaranteed log payments. We can evaluate the bound at
every m with log m > Y.
-/

noncomputable section
namespace Shannon.Complete.Trial.Table.Explicit
open Real

def Priced (P : Profiles) (c : Bool) (u r s : ℝ) : Prop :=
  (H P c:ℝ)/scale + (U P c:ℝ)/(30*scale)*u ≤ 1 ∧
  ((U P c:ℝ)/(30*scale)*r - (H P c:ℝ)/scale)*u ≤ s

theorem pay {P : Profiles} {c : Bool} {n : ℕ} {m u r s : ℝ}
    (e : Priced P c u r s) (hm : 0 < m) (en : (n:ℝ) = m+r) :
    cost P c n (u/m) ≤ 1 + s/m := by
  have z := add_le_add e.1 (div_le_div_of_nonneg_right e.2 hm.le)
  refine le_trans (le_of_eq ?_) z
  unfold cost
  rw [en]
  field_simp
  ring

/-- Here p bounds the *sum* of the two short log charges and q bounds
the long one. The long list gives up twice the additional short budget. -/
structure Inputs (P : Profiles) (d : Deck) (u v r s X Y p q : ℝ) : Prop where
  trials : Admissible P d
  pos : 0 < u
  order : u ≤ v
  nn : 0 ≤ s
  first : Priced P false u r s
  last : Priced P true v r (-2*s)
  low : X ≤ log u
  high : Y ≤ log v
  xy : X ≤ Y
  short : expected P d Ticket.a + expected P d Ticket.b ≤ p
  tall : expected P d Ticket.c ≤ q

def beta (X Y : ℝ) := (X + 2*Y)/3
def base (X Y p q : ℝ) := p+q - (2*X+Y)/3
def correction (X Y p q : ℝ) := (2*q-p - 2*(Y-X)/3) * ((Y-X)/3)

variable {P : Profiles} {d : Deck} {n : ℕ} {u v r s X Y p q m : ℝ}

set_option maxHeartbeats 700000 in
theorem formula (h : Inputs P d u v r s X Y p q) (hn : 4 ≤ n)
    (en : (n:ℝ) = m+r) (hv : v ≤ m) (hl : Y < log m) :
    k n ^ 3 ≤ m * exp (base X Y p q + correction X Y p q/(log m-beta X Y)) := by
  let D := log m - beta X Y
  let δ := (Y-X)/3 / D
  have hd : 0 < D := by unfold D beta; linarith only [h.xy,hl]
  have z : 0 ≤ δ := div_nonneg (div_nonneg (sub_nonneg.mpr h.xy) (by norm_num)) hd.le
  have top : δ ≤ 1 := (div_le_one hd).mpr (by unfold D beta; linarith only [hl])
  have ed : δ * (log m - (X + 2*Y)/3) = (Y-X)/3 := div_mul_cancel₀ _ hd.ne'
  let a := (1-δ)/3
  let b := (1+2*δ)/3
  let T := a*(log m-X)
  have e : T = b*(log m-Y) := by unfold T a b; linarith only [ed]
  have ha : 0 ≤ a := by unfold a; linarith only [top]
  have hab : a ≤ b := by unfold a b; linarith only [z]
  have vp := h.pos.trans_le h.order
  have hm := vp.trans_le hv
  have ta : -T ≤ a*log (u/m) := by
    rw [log_div h.pos.ne' hm.ne']
    unfold T
    linarith only [mul_le_mul_of_nonneg_left h.low ha]
  have tb : -T ≤ b*log (v/m) := by
    rw [e,log_div vp.ne' hm.ne']
    linarith only [mul_le_mul_of_nonneg_left h.high (ha.trans hab)]
  have first := pay h.first hm en
  have last := pay h.last hm en
  rw [mul_div_assoc] at last
  have k0 := estimate h.trials hn (div_pos h.pos hm)
    ((div_le_one hm).mpr (h.order.trans hv)) (div_pos vp hm) ((div_le_one hm).mpr hv)
    (div_nonneg h.nn hm.le) first last ha hab (by unfold a b; ring) ta tb
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.short ha)
      (mul_le_mul_of_nonneg_left h.tall (ha.trans hab))) (le_refl T))
  have : NeZero n := ⟨by omega⟩
  refine (pow_le_pow_left₀ (k_pos n).le k0 3).trans_eq ?_
  rw [← exp_nat_mul,← exp_log hm,← exp_add,log_exp]
  congr 1
  rw [correction,mul_div_assoc]
  change _ = log m + (base X Y p q + _ * δ)
  unfold T a b base
  push_cast
  linarith only [ed]

end Shannon.Complete.Trial.Table.Explicit
