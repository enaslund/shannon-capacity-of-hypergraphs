module

public import Shannon.Spare.Tests

@[expose] public section

/-! # Unconditional extension with a variable number of auxiliary intervals -/

namespace Shannon.Probe.Mask.Stripe
open Set MeasureTheory Alphabet
noncomputable section
variable [regime : Policy] {D : Extension} (V : Prices) (hl : 2*D.e ≤ D.l)

def rate (D : Extension) :=
  (2*V.pay full (arcs D.l (D.U+D.e) (D.U+D.e)) - 1)/D.e

include hl

lemma sum_price (P : Probe V) :
    (1-3*D.e)/2 * V.val P.base + (first D).bill P + (second D).bill P +
      D.e/2 * (∫ u in (0:ℝ)..1, P.earn true u) * V.val P.base ≤
    V.pay full (arcs D.l (D.U+D.e) (D.U+D.e)) * V.val P.base := by
  have h := V.strips (A := full ⊗ₐ P.base) (pieces D P)
    (pieces_meas D P) (read ∘ Prod.fst)
    (read_meas.comp measurable_fst) (convex hl) (by
      intro i j x hx y hy e
      obtain ⟨a,ha,_⟩ := entry hl hx
      obtain ⟨b,hb,_⟩ := entry hl hy
      exact unique hl ha.row ((show read x.1=read y.1 from e).symm ▸ hb.row))
  have hb := (arcs_open D.l (D.U+D.e) (D.U+D.e)).measurableSet
  replace h := h.trans (V.pay_mono (MeasurableSet.iUnion (pieces_meas D P))
    (hb.prod P.base.measurable) (sub hl))
  rw [Fin.sum_univ_four,V.pay_prod (A := full) (B := P.base) hb P.base.measurable,
    V.pay_full] at h
  have hh : V.pay (full ⊗ₐ P.base) (pieces D P 0) = V.pay full (free D) * V.val P.base := by
    exact (V.pay_prod (A := full) (B := P.base) (free_open D).measurableSet
      P.base.measurable).trans (congrArg (V.pay full (free D) * ·) (V.pay_full P.base))
  rw [hh] at h
  have h₀ := V.hidden (B := Box.letter) (Staged.tested
    (free_separates hl V)) (free_open D) Subset.rfl
  rw [free_volume hl] at h₀
  exact le_trans (add_le_add (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_right h₀ P.pos.le) _) _) (center_bound D P)) h

theorem price {e : ℝ} (he : 0 < e) (hs : e ≤ 0.4) {L : List (Step ℝ)}
    (h : ∀ S ∈ L, S.Good) (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1/(2*V.val (interval e))^n) :
    extra e L w - 3 ≤ rate V D := by
  obtain ⟨P,hP,hM⟩ := spare_run V he hs h zero_le_one w hw
  have ht := sum_price V hl P
  have h₁ := hP (first D)
  have h₂ := hP (second D)
  have h₃ : data e true L w 1 1 - data e true L w 1 0 ≤
      ∫ t in (0:ℝ)..1, P.earn true t := by
    have H := valid e true h w 0
    rw [← H.2,← show (∫ t in (0:ℝ)..1, P.earn true (1-t)) =
        ∫ t in (0:ℝ)..1, P.earn true t by
          rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]]
    exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (H.1 _ _)
      ⟨P.integ _ (by fun_prop),P.integ _ (by fun_prop)⟩ (fun x _ => by simpa using hM x)
  rw [first_integral,one_mul] at h₁
  rw [second_integral D e h,one_mul] at h₂
  have ha := (endpoint_valid e w h false 0).2 0 2
  have hb := (endpoint_valid e w h true 0).2 0 2
  rw [ha] at h₁
  rw [ha,hb] at h₂
  simp only [Probe.endpoint,Bool.false_eq_true,ite_true,ite_false] at h₁ h₂
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ D.e/2 by linarith [D.he])) P.pos.le
  rw [rate,le_div_iff₀ D.he]
  apply le_of_mul_le_mul_right _ P.pos
  simp only [extra,total,len,Bool.false_eq_true,ite_false,ite_true]
  linarith only [ht,h₁,h₂,hm]

lemma nonneg : 0 ≤ rate V D := by
  have h := price V hl (e := 1/4) (by norm_num) (by norm_num) (L := []) (by simp)
    (fun n => 1/(2*V.val (interval (1/4)))^n) (fun _ => le_rfl)
  norm_num [extra,Probe.spare,total,data,len,Jet.flat,Jet.above,Jet.anchor,Jet.prim] at h
  exact h

end
end Shannon.Probe.Mask.Stripe
