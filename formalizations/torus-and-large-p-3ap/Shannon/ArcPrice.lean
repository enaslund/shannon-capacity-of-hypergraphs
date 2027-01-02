module

public import Shannon.Arcs

@[expose] public section

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet

variable [regime : Policy] (V : Prices)

lemma Prices.translate_arc {K : Set UnitAddCircle} (hk : IsOpen K) (t : UnitAddCircle) :
    V.pay full K ≤ V.pay full ((· + t) ⁻¹' K) :=
  V.pay_affine (B := Box.letter) hk.measurableSet (AddMonoidHom.id _)
    (MeasurePreserving.id _) (w := 0) (by simp) t

lemma Prices.band_value {e q : ℝ} (h : 1+e ≤ q) :
    V.val (interval e) ≤ V.pay full (band 0 q) := by
  apply (V.translate_arc (band_open (-e) 1) (angle (-e))).trans
  apply V.pay_mono ((band_open _ _).preimage (by fun_prop)).measurableSet
    (band_open _ _).measurableSet
  rintro a ⟨r,⟨hr,hs⟩,he⟩
  exact ⟨r - -e,⟨by linarith,by linarith⟩,by rw [map_sub,he,add_sub_cancel_right]⟩

lemma Prices.short_band {q : ℝ} (hq : q ≤ 1) : q ≤ 2 * V.pay full (band 0 q) := by
  have hs : Separates 2 (band 0 q) := by
    let E := band 0 q
    have hl : ∀ x y z, inside E x y z → 2*rep 0 y ≤ rep 0 x + rep 0 z := by
      rintro _ _ _ ⟨⟨x,⟨hx,hx'⟩,rfl⟩,⟨y,⟨hy,hy'⟩,rfl⟩,⟨z,⟨hz,hz'⟩,rfl⟩,h⟩
      rw [← map_add,← map_add] at h
      have hg := angle_inj (by linarith) (by linarith) h
      rw [rep_angle ⟨hx,by linarith⟩,rep_angle ⟨hy,by linarith⟩,rep_angle ⟨hz,by linarith⟩]
      linarith
    apply (Staged.measure _ (rep_meas 0) hl).mono
    rintro x y z ⟨_,hh,_⟩
    have h := congrArg angle hh
    rw [angle_rep,angle_rep] at h
    rw [h]
  have hh := V.hidden (B := Box.letter) (Staged.tested hs) (band_open _ _) Subset.rfl
  rw [band_volume (by linarith),sub_zero] at hh
  change max 0 q / 2 ≤ V.pay full _ at hh
  linarith [le_max_right 0 q]

namespace Shape
variable (p : Shape)

omit regime in
lemma high_sep {q} (hq : q ∈ Ioo (p.A+1) p.top) : Separates 2 (p.high q) := by
  have hl : ∀ x y z, inside (p.high q) x y z → 2*p.readZ q y ≤ p.readZ q x+p.readZ q z := by
    rintro x y z ⟨hx,hy,hz,he⟩
    obtain ⟨a,ha,ha'⟩ := p.z_eq hx hq
    obtain ⟨b,hb,hb'⟩ := p.z_eq hy hq
    obtain ⟨c,hc,hc'⟩ := p.z_eq hz hq
    apply lift_order ha hb hc (p.ht_lt hq.1)
    rw [two_mul,map_sub,map_sub,map_add,ha',hb',hc',sub_sub,sub_eq_zero,add_add_add_comm,
      add_add_add_comm x,he]
  have hm : Measurable (p.readZ q) :=
    (rep_meas 0).comp (show Measurable (fun x => 2 • (x+angle (p.offset q))) by fun_prop)
  apply (Staged.measure _ hm hl).mono
  rintro x y z ⟨_,hh,_⟩
  have h := congrArg angle hh
  simp only [readZ,angle_rep,smul_add,add_left_inj] at h
  exact h

lemma wing_price {q} (hq : q ∈ Ioo (p.A+1) p.top) :
    p.peak (p.ht q) / 2 ≤ 2 * V.pay full (p.slice q) := by
  have ho : IsOpen (p.high q) := p.high_open.preimage (continuous_const.prodMk continuous_id)
  have hs : p.high q ⊆ p.slice q := fun _ h => .inr ⟨hq.1,p.high_sub _ h⟩
  have hh := (V.hidden (B := Box.letter) (Staged.tested (p.high_sep hq)) ho Subset.rfl).trans
    (V.pay_mono ho.measurableSet (p.slice_at _).measurableSet hs)
  rw [p.high_volume q hq] at hh
  change p.peak _ / 4 ≤ V.pay full _ at hh
  linarith

lemma base_price {q} (hq : q < p.A+1) :
    V.pay full (band 0 (p.width q)) ≤ V.pay full (p.slice q) := by
  apply (V.translate_arc (band_open 0 _) (angle (p.a*q/2))).trans
  apply V.pay_mono ((band_open _ _).preimage (by fun_prop)).measurableSet
    (p.slice_at _).measurableSet
  exact fun _ h => .inl ⟨hq,h⟩

end Shape
end
end Shannon
