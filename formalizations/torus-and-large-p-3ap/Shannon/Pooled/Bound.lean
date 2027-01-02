module

public import Shannon.Pooled.Evaluate

@[expose] public section

/-!
# Convex lower estimate for pooled interval tests
-/

namespace Shannon.Probe.Pooled
noncomputable section
open Set

variable [regime : Policy] (V : Prices) {x : ℝ}

lemma Segment.lower (S : Segment) (h : S.check) (hx : x ∈ Ico (S.a:ℝ) S.b) :
    1+pooledGain x < 2*V.val (interval x) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb,hh,hw,hf⟩,hp⟩ := h
  have hx₀ : 0 < x := lt_of_lt_of_le (by exact_mod_cast ha) hx.1
  have hx₁ : x ≤ 0.4 := by
    have : (S.b:ℝ) ≤ 2/5 := by simpa using (Rat.cast_le (K := ℝ)).mpr hb
    linarith [hx.2]
  have hw' : 1 ≤ (S.w:ℝ) := by exact_mod_cast hw
  have hf' : (1+(S.w:ℝ))*x ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx.2.le (by linarith : 0 ≤ 1+(S.w:ℝ))).trans
      (by exact_mod_cast hf)
  let R : Rule := ⟨x,S.h,S.w,hx₀,by exact_mod_cast hh,hw',hf'⟩
  let z := (x-S.a)/(S.b-x)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hx.2).le
  let g := ((curve S.a:ℝ)+z*curve S.b)/(1+z)
  have hat : At S R z g := by
    refine ⟨rfl,rfl,?_,(mul_div_cancel₀ _ (by positivity : 1+z ≠ 0)).symm⟩
    dsimp [z,R]
    linarith only [div_mul_cancel₀ (x-S.a) (sub_pos.mpr hx.2).ne']
  have hg : pooledGain x ≤ g := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+z)
    rw [← hat.gain]
    exact chord hz hat.edge
  have hh := Poly.positive z hz hp
  rw [hat.gap_val] at hh
  exact lt_of_le_of_lt (add_le_add_right hg 1) (R.criterion V hx₁
    (sub_pos.mp (pos_of_mul_pos_right hh (by positivity))))

lemma covers.lower {r : ℚ} {L : List Segment} {a : ℚ} (h : covers r L a)
    (hx : x ∈ Icc (a:ℝ) r) : 1+pooledGain x < 2*V.val (interval x) := by
  induction L generalizing a with
  | nil =>
    simp [covers] at h
    exact (((Rat.cast_lt (K := ℝ)).mpr h).not_ge (hx.1.trans hx.2)).elim
  | cons S L ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases lt_or_ge x (S.b:ℝ) with hl|hl
    · exact S.lower V h.1.2 ⟨(Rat.cast_le.mpr h.1.1).trans hx.1,hl⟩
    exact ih h.2 ⟨hl,hx.2⟩

theorem bound (hx : 0 < x) (hx' : x ≤ 1/4) :
    1+pooledGain x < 2*V.val (interval x) := by
  rcases le_total x 0.044 with h|h
  · have hg : pooledGain x = 0.091*x := by
      unfold pooledGain
      repeat rw [max_eq_right (by linarith)]
      ring
    rw [hg]
    exact Mix.gain hx (by linarith) V
  apply covers.lower V checked
  norm_num
  constructor <;> linarith

end
end Shannon.Probe.Pooled
