module

public import Shannon.EdgeBinary
public import Shannon.AdmSupport

@[expose] public section

/-!
# Affine cost estimates for the signed edge

The reset operation changes a gate's reference mass. At a sum it permits
the independently supplied rational shares to determine the weights
in the arithmetic–geometric mean inequality. Each child keeps all the
affine costs incurred in the preceding calculations.
-/

namespace Shannon.Edge

open Tensor Target AdmCircuit

def reset (m : ℕ) (t : Term) : Term :=
  if t.m = 0 then t else ⟨m,plus [-Logarithm.logLower t.m m] t.g⟩

lemma reset_ok {y : ℕ → ℝ} {t : Term} {r : ℝ} (m : ℕ) (h : Valid (costs y) t r) :
    Valid (costs y) (reset m t) r := by
  unfold reset
  split
  · exact h
  next hp =>
    have ht := Nat.pos_of_ne_zero hp
    obtain ⟨hr,hc⟩ := h.2 ht
    refine ⟨h.1,fun hm => ⟨hr,?_⟩⟩
    change 0 < m at hm
    have hl := Logarithm.log_lower ht hm
    change (Logarithm.logLower t.m m : ℝ)/D ≤ rightBound ((t.m:ℝ)/m) at hl
    have he : rightBound ((t.m:ℝ)/m) = rightBound (mass t.m) - rightBound (mass m) := by
      rw [show (t.m:ℝ)/m = mass t.m / mass m by
            unfold mass; rw [div_div_div_cancel_right₀ dr.ne'],
        rightBound,rightBound,rightBound,
        Real.log_div (mass_pos ht).ne' (mass_pos hm).ne',sub_div]
    rw [he] at hl
    simp only [cost_plus,cost,costs,Int.cast_neg,mul_one,add_zero,add_div,neg_div]
    linarith

variable {V : Global cap} {g : Grid} (d : Contacts V g)

noncomputable def coords (i : ℕ) := if i%2 = 0 then d.X (i/2) else d.Y (i/2)

lemma box (i : ℕ) : coords d i ∈ Set.Ioc (0:ℝ) 1 := by
  unfold coords
  split
  · exact ⟨d.xp _,d.xle _⟩
  · exact ⟨d.yp _,d.yle _⟩

lemma floor (i : ℕ) : (1:ℝ)/base ≤ coords d i := by
  unfold coords
  have hb : (0:ℝ) ≤ base := by positivity
  split
  · exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast freq_pos g (i/2) : (1:ℝ) ≤ freq g (i/2)) hb) (d.lowX _)
  · exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast comp_pos g (i/2) : (1:ℝ) ≤ comp g (i/2)) hb) (d.lowY _)

def xt (i : ℕ) := leaf D (2*i) false
def yt (i : ℕ) := leaf D (2*i+1) false
def pt (g : Grid) (i : ℕ) := Adm.frac (freq g i) base
def qt (g : Grid) (i : ℕ) := Adm.frac (comp g i) base
def sx (g : Grid) (i : ℕ) := prod (pt g i) (leaf D (2*i) true)
def sy (g : Grid) (i : ℕ) := prod (qt g i) (leaf D (2*i+1) true)

lemma xt_ok (i : ℕ) : Valid (costs (coords d)) (xt i) (d.X i) := by
  simpa [coords,xt] using input (box d) D (2*i) false

lemma yt_ok (i : ℕ) : Valid (costs (coords d)) (yt i) (d.Y i) := by
  simpa [coords,yt,show (2*i+1)%2 ≠ 0 by omega,show (2*i+1)/2 = i by omega] using
    input (box d) D (2*i+1) false

lemma pt_ok (i : ℕ) : Valid (costs (coords d)) (pt g i) (p g i) :=
  Adm.frac_ok (by decide)
lemma qt_ok (i : ℕ) : Valid (costs (coords d)) (qt g i) (q g i) :=
  Adm.frac_ok (by decide)

lemma sx_ok (i : ℕ) : Valid (costs (coords d)) (sx g i) (p g i/d.X i) := by
  rw [div_eq_mul_inv]
  exact (pt_ok d i).prod (by simpa [coords] using input (box d) D (2*i) true)

lemma sy_ok (i : ℕ) : Valid (costs (coords d)) (sy g i) (q g i/d.Y i) := by
  rw [div_eq_mul_inv]
  refine (qt_ok d i).prod ?_
  simpa [coords,show (2*i+1)%2 ≠ 0 by omega,show (2*i+1)/2 = i by omega] using
    input (box d) D (2*i+1) true

def totalTwo (s t : ℕ) (x y : Term) :=
  add (reset (s*D) x) (reset (t*D) y)

lemma two_ok {x y : Term} {a b : ℝ} (s t : ℕ) (hx : Valid (costs (coords d)) x a)
    (hy : Valid (costs (coords d)) y b) :
    Valid (costs (coords d)) (totalTwo s t x y) (a+b) :=
  Valid.add (nn (box d)) (reset_ok _ hx) (reset_ok _ hy)

end Shannon.Edge
