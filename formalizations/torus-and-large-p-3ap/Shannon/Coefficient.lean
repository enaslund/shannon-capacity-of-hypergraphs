module

public import Shannon.Run
public import Shannon.Payments
public import Shannon.ArcPrice

@[expose] public section

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet

namespace Probe
variable [regime : Policy] (V : Prices)

def attained := insert (0:ℝ) (Set.range fun P : Probe V => J 1 0 P.earn - 2)
def coeff := sSup (attained V)

lemma bound : BddAbove (attained V) := by
  refine ⟨1,?_⟩
  rintro _ (rfl|⟨P,rfl⟩)
  · norm_num
  have h := P.quotient (by norm_num : (0:ℝ)<1/2) le_rfl 1 0
  have ht : V.val (interval (1/2)) ≤ 3/4 := by
    apply (V.bounds _).2.trans
    unfold Alphabet.vol
    rw [interval_support,band_volume (by norm_num)]
    norm_num
  linarith

lemma coeff_nonneg : 0 ≤ coeff V := le_csSup (bound V) (.inl rfl)

lemma le_coeff (T : Probe V) : J 1 0 T.earn - 2 ≤ coeff V :=
  le_csSup (bound V) (.inr ⟨T,rfl⟩)

lemma apply_coeff {x y : ℝ} (hx : 0 < x) (hy : 1 ≤ y)
    (h : ∀ T : Probe V, 1+x*(J 1 0 T.earn - 2) ≤ y) : 1+x*coeff V ≤ y := by
  rw [←le_sub_iff_add_le',mul_comm,← le_div_iff₀ hx]
  apply csSup_le (show (attained V).Nonempty from ⟨0,.inl rfl⟩)
  rintro _ (rfl|⟨T,rfl⟩)
  · exact div_nonneg (sub_nonneg.mpr hy) hx.le
  rw [le_div_iff₀ hx]
  linarith [h T]

lemma slope {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) :
    1 + e * coeff V ≤ 2 * V.val (interval e) :=
  apply_coeff V he (by linarith [V.interval_lower he.le]) fun T => T.quotient he hs 1 0

end Probe

namespace Shape
open Probe
variable [regime : Policy] (V : Prices) (p : Shape)

lemma extended (ok : regime.split) {q e : ℝ} (hq : q ∈ Ioo (p.A+1) p.top)
    (he : 0 < e) (hs : 2*e ≤ 1 - p.ell (p.ht q)/2)
    (hk : 1+p.ell (p.ht q)/2+e ≤ min (p.ht q) p.M) :
    p.peak (p.ht q)/2 + e*coeff V ≤ 2*V.pay full (p.slice q) := by
  let D : Extension := ⟨p.ell (p.ht q),e,le_max_left _ _,he,hs⟩
  have h₀ : p.U (p.ht q) = 1+p.ell (p.ht q)/2 :=
    min_eq_right (by linarith [(le_min_iff.mp hk).1])
  have hl : p.peak (p.ht q) / 2 = 1 := by
    rw [← p.peak_eq (p.ht_pos hq.2) (p.ht_lt hq.1),h₀,
      min_eq_left (by linarith [(le_min_iff.mp hk).2]),max_eq_right (by linarith),
      max_eq_right (by linarith [show 0 ≤ p.ell (p.ht q) from le_max_left _ _])]
    ring
  rw [hl]
  apply apply_coeff V he
  · have hh := p.wing_price V hq
    rwa [hl] at hh
  intro T
  let B := arcs D.l (D.U+D.e) (D.U+D.e)
  apply (D.quotient T 1 0 ok).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (V.translate_arc (K := B) (arcs_open _ _ _) (angle (p.offset q))).trans
  apply V.pay_mono ((arcs_open _ _ _).preimage (by fun_prop)).measurableSet
    (p.slice_at _).measurableSet
  intro x hx
  refine .inr ⟨hq.1,?_⟩
  have hh : D.U+D.e ≤ min (p.ht q) p.M := hk
  rcases hx with ⟨t,⟨ha,hb⟩,he⟩|⟨t,⟨ha,hb⟩,he⟩
  · exact .inl ⟨t,⟨ha,by linarith [(le_min_iff.mp hh).1]⟩,he⟩
  exact .inr ⟨t,⟨ha,by linarith⟩,he⟩

end Shape
end
end Shannon
