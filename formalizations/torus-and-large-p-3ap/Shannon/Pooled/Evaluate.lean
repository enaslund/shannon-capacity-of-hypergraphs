module

public import Shannon.Pooled.Rows

@[expose] public section

/-!
# Evaluating the polynomial certificate
-/

namespace Shannon.Probe.Pooled
noncomputable section
open Poly

structure At (S : Segment) (R : Rule) (z g : ℝ) : Prop where
  height : R.h = S.h
  width : R.w = S.w
  edge : (S.a:ℝ)+z*S.b = (1+z)*R.e
  gain : (curve S.a:ℝ)+z*curve S.b = (1+z)*g

namespace At
variable {S : Segment} {R : Rule} {z g : ℝ} (h : At S R z g)
include h

lemma edge_val (p) : val z (S.edge p) = (1+z)*R.e*val z p := by
  rw [Segment.edge,val_times,h.edge]

lemma gain_val (p) : val z (S.gain p) = (1+z)*g*val z p := by
  rw [Segment.gain,val_times,h.gain]

lemma power_val (k) : val z (S.power k) = (1+z)^k*(1+g)^k := by
  rw [Segment.power,val_powers,← mul_pow]
  push_cast
  congr 1
  linarith only [h.gain]

lemma side_val (b p) : val z (S.side b p) = (1+z)*R.c b * val z p := by
  rw [Segment.side,val_times]
  congr 1
  rw [Rule.c,Rule.r,h.width]
  cases b <;> simp only [Segment.d,ite_true,ite_false,Bool.false_eq_true] <;>
    push_cast <;> linarith only [h.edge,congrArg ((S.w:ℝ)*·) h.edge]

lemma ell : (S.l:ℝ) = R.l := by rw [Segment.l,Rule.l,h.width,h.height]; push_cast; rfl

lemma shift_val {p : ℕ → ℚ → Poly} {f : Jet ℝ} {a : ℝ}
    (hp : ∀ n x, val z (p n x) = a * f (n+1) x) (b n x) :
    val z (S.shift b p n x) = (1+z)*a * R.window b f (n+1) x := by
  have hw : (S.w:ℝ) = R.w := h.width.symm
  have hh : (S.h:ℝ) = R.h := h.height.symm
  cases b <;>
    simp only [Segment.shift,val_add,h.side_val,h.edge_val,val_scale,val_sub,hp,
      ite_true,ite_false,Bool.false_eq_true,Rule.window,Rule.r,Rat.cast_sub,
      Rat.cast_div,hw,hh,h.ell,val] <;> ring

lemma count_val (b k n x) :
    val z (S.count b k n x) = (1+z)^k * R.scores (1+g) b k (n+1) x := by
  induction k generalizing n x with
  | zero =>
    by_cases hx : 0 < x
    · simp [Segment.count,hx,val,Rule.scores,Segment.basic_val hx b n]
    have ht : (x:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hx
    rw [Segment.count,ite_eq_right hx,val,Rule.scores]
    rcases ht.lt_or_eq with hx'|hx'
    · cases b <;> simp [initial,not_le.mpr hx',not_lt.mpr hx'.le]
    simp [initial,hx']
  | succ k ih =>
    by_cases hx : 0 < x
    · rw [Segment.count,ite_eq_left hx,val_add,h.shift_val ih,Rule.scores]
      cases b <;>
        simp only [ite_true,ite_false,Bool.false_eq_true,val_scale,h.gain_val,h.power_val,
          val,Segment.basic_val hx true n,pow_succ] <;> ring
    have ht : (x:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hx
    have hz : R.scores (1+g) b (k+1) (n+1) x = 0 := R.vanish _ _ _ _ _ ht
    rw [Segment.count,ite_eq_right hx,val,hz,mul_zero]

lemma gap_val :
    val z S.gap = (1+z)^(S.k+1) *
      (R.e * (R.scores (1+g) false S.k 1 2 - R.scores (1+g) true S.k 1 1) -
        (R.e+g)*(1+g)^S.k) := by
  simp only [Segment.gap,val_sub,val_add,h.edge_val,h.gain_val,h.count_val,h.power_val,
    zero_add,Rat.cast_ofNat,Rat.cast_one,pow_succ]
  ring

end At

end
end Shannon.Probe.Pooled
