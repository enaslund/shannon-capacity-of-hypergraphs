module

public import Shannon.AdmCorners

@[expose] public section

/-!
# Signed contacts for a common valuation

The three positive frequencies select a contact of the signed unit ball.
Testing its support after swapping the arms orders the two arm weights,
so equal frequencies need just one variable.
-/

noncomputable section
namespace Shannon.AdmVal
open Tensor Target

variable {Ω : Graph}

structure Point (V : Global Ω) where
  p : ℝ
  q : ℝ
  r : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  p_pos : 0 < p
  q_pos : 0 < q
  r_pos : 0 < r
  sum : p + q + r = 1
  px : p ≤ x
  qy : q ≤ y
  rz : r ≤ z
  x_le : x ≤ 1
  y_le : y ≤ 1
  z_le : z ≤ 1
  unit : A V x y z = 1
  line : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    p / x * a + q / y * b + r / z * c ≤ A V a b c

namespace Point

variable {V : Global Ω} (t : Point V)

lemma xp : 0 < t.x := t.p_pos.trans_le t.px
lemma yp : 0 < t.y := t.q_pos.trans_le t.qy
lemma zp : 0 < t.z := t.r_pos.trans_le t.rz

lemma binary {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    t.p/t.x*a + t.q/t.y*b ≤ S V b a := by
  simpa using (t.line ha hb le_rfl).trans (Adm.A_binary V hb ha)

lemma arms : t.q/t.y + t.r/t.z ≤ 1 := by
  have h : A V 0 1 1 ≤ 1 := by
    conv_rhs => rw [← Binary.atom_price V 1 zero_lt_one]
    refine signed.of_active V _ (fun _ => ()) ?_ ?_
    · have hn (i : {i // (0 : ℝ) < ![0,1,1] i}) : i.val ≠ 0 := by
        intro e
        have j := i.property
        rw [e] at j
        exact lt_irrefl _ j
      exact fun i j k _ => .inr (.inl ⟨hn i,hn j,hn k⟩)
    · rintro ⟨i,h⟩
      fin_cases i
      · exact (lt_irrefl _ h).elim
      · rfl
      · rfl
  simpa using (t.line le_rfl zero_le_one zero_le_one).trans h

private lemma compare : (t.y-t.z) * (t.q*t.z-t.r*t.y) ≥ 0 := by
  have h := t.line t.xp.le t.zp.le t.yp.le
  rw [A_swap,t.unit,div_mul_cancel₀ _ t.xp.ne'] at h
  have hy := t.yp
  have hz := t.zp
  field_simp at h
  linarith only [h,congrArg (fun a => a*t.y*t.z) t.sum]

lemma ordered (h : t.q ≥ t.r) : t.y ≥ t.z := by
  by_contra! e
  have ht : 0 < t.q*t.z-t.r*t.y :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left e t.r_pos).trans_le
      (mul_le_mul_of_nonneg_right h t.zp.le))
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr e) ht).not_ge t.compare

lemma tied (h : t.q = t.r) : t.y = t.z := by
  apply le_antisymm _ (t.ordered h.ge)
  by_contra! e
  have ht : t.q*t.z-t.r*t.y < 0 := by
    rw [h]
    exact sub_neg.mpr (mul_lt_mul_of_pos_left e t.r_pos)
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr e) ht).not_ge t.compare

theorem exists_at (V : Global Ω) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : p + q + r = 1) :
    ∃ t : Point V, t.p = p ∧ t.q = q ∧ t.r = r := by
  obtain ⟨w,h⟩ := (signed.contactLaws V).exists_contact (p := ![p,q,r])
    (by intro i; fin_cases i <;> simp [hp.le,hq.le,hr.le])
    (by simpa [Fin.sum_univ_succ,add_assoc] using hs)
  refine ⟨⟨p,q,r,w 0,w 1,w 2,hp,hq,hr,hs,h.le 0,h.le 1,h.le 2,
    (signed.lower V w 0).trans_eq h.unit,(signed.lower V w 1).trans_eq h.unit,
    (signed.lower V w 2).trans_eq h.unit,?_,?_⟩,rfl,rfl,rfl⟩
  · rw [A,show ![w 0,w 1,w 2] = w by funext i; fin_cases i <;> rfl,h.unit]
  · intro a b c ha hb hc
    have e := h.support ![a,b,c] (by intro i; fin_cases i <;> simp [ha,hb,hc])
    simpa [Fin.sum_univ_succ,A,div_mul_eq_mul_div,add_assoc] using e

end Point
end Shannon.AdmVal
