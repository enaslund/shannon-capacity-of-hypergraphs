module

public import Shannon.Short

@[expose] public section

/-!
# A uniform positive starting price

An unrestricted high letter pays for a short row near the transition.
From every short row, even after a cut, we can reach this interval.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree Law

structure Start (p : Law) : Prop where
  high : p.A 0.36 + 1 + 3*p.d ≤ 0.9
  top : 1 ≤ p.b 0.36-3*p.D
  mid : p.short (-0.065)
  low : p.A (-0.065)+3*p.d ≤ 0.4
  edge : 0.43 ≤ p.b (-0.065)-3*p.D
  go : -0.06 ≤ p.b (-0.5)-0.02
  fee : -0.4 ≤ p.fee (-0.5) 0
  room : 0.02 ≤ 3*p.D

variable {p : Law} [regime : Policy] {V : Prices} {H F : Family}
  {B : Bid p} (m : p.Clear) (s : Start p) (d : B.Context V H F)

include s d in
lemma start_high : 0 < cash V F 0.4 := by
  have hp : 0 < V.pay full (band 0 0.1) := by
    linarith [V.short_band (by norm_num : (0.1:ℝ) ≤ 1)]
  apply lt_of_lt_of_le _ (before V d.mono (by norm_num : (0.36:ℝ) < 0.4))
  have ht := V.translate_arc (band_open 0 0.1) (angle (-0.9))
  have hb := head_price V ((band_open 0 0.1).preimage
    (show Continuous (· + angle (-0.9)) by fun_prop))
  apply ((div_pos (hp.trans_le ht) (Box.letter.pos V)).trans_le hb).trans_le
  have ho := ((band_open 0 0.1).preimage (show Continuous (· + angle (-0.9)) by
    fun_prop)).preimage head_cont
  apply budget.mono V ho isOpen_interior
  apply interior_maximal _ ho
  rw [d.fixed]
  rintro X ⟨r,⟨hr,hr'⟩,he⟩
  have hl : r - -0.9 > p.A 0.36 + 1 + 3*p.d := by linarith [s.high]
  have hu : r - -0.9 < p.b 0.36 - 3*p.D := by linarith [s.top]
  refine ⟨0.36,le_rfl,r - -0.9,?_,⟨?_,?_⟩,?_,?_,.inr ⟨?_,?_⟩⟩
  · rw [map_sub,he,add_sub_cancel_right]
  · linarith [p.dpos]
  · linarith [p.Dpos]
  · linarith
  · intro hk; linarith
  · linarith [p.dpos]
  · intro hk; exfalso; linarith

include d m in
lemma start_part {x l u v k t} (hx : p.short x) (hl : 0 ≤ l)
    (hu : p.A x+l ≤ u) (hv : v ≤ p.b x) (hg : p.A x+3*p.d ≤ u)
    (hw : u ≤ v) (ht : t ≤ u) (hk : 0 ≤ k)
    (ho : ∀ r ∈ Ioo u v, Offer V k (p.strict H x r)) :
    (v-u)*(k*cash V F t) ≤ B.c*quote V (p.shortened F x l) := by
  have hm := m.good hx
  have hb := (stream V H F hx l).bound hw (intervalIntegrable_const
    (c := k*cash V F t)) (by
      intro r hr
      have hh : p.A x+l < r := hu.trans_lt hr.1
      have h₀ : p.A x < r := by linarith
      have h₁ : r ∈ Ioo (simple hx).a ((simple hx).a+(simple hx).J) := by
        rw [simple_right]; exact ⟨h₀,hr.2.trans_le hv⟩
      have h₂ := Frame.plain V hm d.aux_mono d.fixed h₁
        (by linarith [h₁.2,show (simple hx).J ≤ 1 from hx.2])
        (show p.A x + 2*0 < r by linarith) (hg.trans_lt hr.1)
      exact le_trans (mul_le_mul_of_nonneg_left (cash_mono V d.mono
        ((ht.trans hr.1.le))) hk) (Frame.receive V hk (OfferPortion (ho _ hr) hh) h₂))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  have hu' : v ≤ u+2 := by
    have ha := hx.2
    unfold L at ha; linarith
  exact hb.trans ((Frame.income_le V (S := simple hx) (x := x) (e := p)
    (K := p.portion H x l) d.aux_safe d.safe hw hu').trans
    (mul_le_mul d.upper (quote_mono V (sub_shortened m d hx)) (quote_bounds V _).1 B.cp.le))

include d m s

lemma start_mid : 0 < quote V (F (-0.065)) := by
  have hp := start_high s d
  have he := start_part m d s.mid (l := 0) (u := 0.4) (v := 0.43) (t := 0.4) (k := 1)
    le_rfl (by linarith [s.low,p.dpos]) (by linarith [s.edge,p.Dpos]) s.low
    (by norm_num) le_rfl zero_le_one (fun r hr =>
      Law.strict_free V (by linarith [hr.2,s.edge]))
  have ht : 0 < B.c*quote V (p.shortened F (-0.065) 0) := lt_of_lt_of_le
    (by linarith only [hp]) he
  exact (pos_of_mul_pos_right ht B.cp.le).trans_le (quote_mono V inter_subset_left)

lemma start_cut {x l} (hx : p.short x) (hl : l ∈ Icc 0 (p.allowance x)) :
    0.02*(cash V H (-0.4)*cash V F (-0.06)) ≤ B.c*quote V (p.shortened F x l) := by
  have he : -0.06 ≤ p.b x-0.02 := s.go.trans (by linarith [p.b_mono hx.1.le])
  have h₀ := hl.2
  unfold allowance L at h₀
  have hs := start_part m d hx hl.1 (u := p.b x-0.02) (v := p.b x)
    (by linarith [s.room]) le_rfl (by linarith [s.room,m.split hx])
    (by linarith) he (cash_bound V H (-0.4)).1
    (fun r hr => Law.strict_paid V (cash_mono V d.aux_mono (by
      apply s.fee.trans
      unfold Law.fee
      linarith [mul_nonneg p.mu_nonneg (sub_nonneg.mpr hr.2.le),
        mul_le_mul_of_nonneg_left hx.1.le p.kpos])))
  rwa [sub_sub_cancel] at hs

lemma seed {M} (hb : B.Bounded M) (hg : 0 < B.aux (-0.4)) :
    ∃ a > 0, B.Backed V F a := by
  have hf := start_mid m s d
  let w := 0.02*(cash V H (-0.4)*cash V F (-0.06))/B.c
  have hw : 0 < w := div_pos (mul_pos (by norm_num) (mul_pos
    (hg.trans_le (d.funded _ (by norm_num))) (hf.trans_le
      (before V d.mono (by norm_num : (-0.065:ℝ) < -0.06))))) B.cp
  let a := min w (quote V (F (-0.065)))/(M+B.ε)
  have hm : 0 < M+B.ε := add_pos hb.pos B.ep
  have ha : 0 < a := div_pos (lt_min hw hf) hm
  have he {u} (hu : u ≤ M) : a*(u+B.ε) ≤ min w (quote V (F (-0.065))) := by
    apply (mul_le_mul_of_nonneg_left (add_le_add_left hu _) ha.le).trans
    exact (div_mul_cancel₀ _ hm.ne').le
  have hc {x l} (hx : p.short x) (hl : l ∈ Icc 0 (p.allowance x)) :
      w ≤ quote V (p.shortened F x l) := by
    exact (div_le_iff₀ B.cp).mpr (by rw [mul_comm _ B.c]; exact start_cut m s d hx hl)
  have hi : B.Improvement V F a := by
    refine ⟨?_,fun x hx l hl => ?_⟩
    · intro x hx
      rcases le_total x (-0.065) with h|h
      · have hj : p.short x := ⟨hx,(p.L_mono h).trans s.mid.2⟩
        have hz : 0 ∈ Icc 0 (p.allowance x) :=
          ⟨le_rfl,by unfold allowance; linarith [m.gap x hj,p.dpos]⟩
        exact ((he (hb.top x hx)).trans (min_le_left _ _)).trans
          ((hc hj hz).trans (quote_mono V inter_subset_left))
      exact ((he (hb.top x hx)).trans (min_le_right _ _)).trans (quote_mono V (d.mono h))
    exact ((he (hb.low x hx l hl)).trans (min_le_left _ _)).trans (hc hx ⟨hl.1,hl.2.le⟩)
  exact ⟨_,mul_pos ha (add_pos zero_lt_one (div_pos B.ep hb.pos)),hi.next d.mono ha.le hb⟩

end
end Shannon.Row
