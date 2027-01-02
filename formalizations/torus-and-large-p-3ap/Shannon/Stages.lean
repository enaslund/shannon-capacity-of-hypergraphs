module

public import Shannon.RowPrice

@[expose] public section

/-! # The three ranges of a row -/

namespace Shannon.Row.Frame
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

variable {p : Law} (S : Frame p) (e : Law) (x : ℝ)

/-- These inequalities suffice even when the interval parameters
are chosen anew at each input. -/
structure Good : Prop where
  low : S.Limits e x
  width : ∀ r ∈ Ioo S.a (S.a+S.J), r < e.A x+3*e.d →
    p.L r ≤ 1 ∧ S.V (r-S.a) ≤ e.Φ x r
  far : ∀ r ∈ Ioo S.a (S.a+S.J), r < S.a+2*S.W → p.L r < 2
  small : ∀ r ∈ Ioo S.a (S.a+S.J), S.a+1.5 < r → p.L (flip r) ≤ 1
  endpt : ∀ w ∈ Ioo 0 S.W, S.a+w < e.A x+3*e.d →
    p.C-e.Φ x (S.a+w) ≤ S.ask w
  enough : ∀ r ∈ Ioo S.a (S.a+S.J), S.a+1+S.W < r → e.A x+3*e.d ≤ r-1

variable {S e x} {H F : Family} {Y : Tree} {r : ℝ}

lemma low_slot (a : S.Good e x) (hm : Monotone H) (hf : F = p.step p H H F)
    (hr : r ∈ Ioo S.a (S.a+S.J)) (hb : r < S.a+1)
    (h : p.move r Y ∈ F r)
    (hu : r < S.a+2*S.W ∨ r < e.A x+3*e.d →
      S.V (r-S.a) < 2 ∧ p.move r Y ∈ p.cut F r (S.V (r-S.a))) :
    S.Slot H F r Y ∧ p.admissible e H F x r Y := by
  refine ⟨⟨hr,.inl ⟨hb,h,fun k => ?_⟩⟩,.inl ⟨h,fun k => ?_⟩⟩
  · have hk : r < S.a+2*S.W := by linarith
    exact Law.cut_stop hm hf (hu (.inl hk)).2 (a.far r hr hk) (hu (.inl hk)).1
  have hk := a.width r hr k
  exact (Law.cut_leg hm hf (hu (.inr k)).2 hk.1 (hu (.inr k)).1).mono le_rfl hk.2

lemma high_slot (a : S.Good e x) (hm : Monotone H) (hf : F = p.step p H H F)
    (hr : r ∈ Ioo S.a (S.a+S.J)) (hb : S.a+1+S.W < r)
    (h : p.move (flip r) ((-2:ℤ) • Y) ∈ F (flip r))
    (hu : S.a+1.5 < r → S.top (r-S.a-1.5) < 2 ∧
      p.move (flip r) ((-2:ℤ) • Y) ∈ p.cut F (flip r) (S.top (r-S.a-1.5))) :
    S.Slot H F r Y ∧ p.admissible e H F x r Y := by
  refine ⟨⟨hr,.inr (.inr ⟨hb,h,fun k =>
    Law.cut_leg hm hf (hu k).2 (a.small r hr k) (hu k).1⟩)⟩,.inr ⟨?_,?_⟩⟩
  · linarith [S.pos,a.low.left]
  exact fun k => ((a.enough _ hr hb).not_gt k).elim

lemma divided_slot (a : S.Good e x) (hr : r ∈ Ioo S.a (S.a+S.J))
    (hb : r-S.a-1 ∈ Ioo 0 S.W)
    (h : Y ∈ p.screen H F r (S.V (r-S.a-1)) (S.ask (r-S.a-1)) (S.last (r-S.a-1))) :
    S.Slot H F r Y ∧ p.admissible e H F x r Y := by
  refine ⟨⟨hr,.inr (.inl ⟨hb,h.1.guards,fun _ => h.2.covers⟩)⟩,.inr ⟨?_,?_⟩⟩
  · linarith [a.low.left,hb.1]
  intro hc
  apply h.2.covers.mono le_rfl
  have h' := a.endpt _ hb (by linarith)
  rwa [show S.a+(r-S.a-1)=r-1 by ring] at h'

variable [regime : Policy] (V : Prices)

section
variable (a : S.Good e x) (hm : Monotone H) (hf : F = p.step p H H F)
  (hr : r ∈ Ioo S.a (S.a+S.J))

include a hm hf hr

lemma ordinary (hb : r < S.a+1)
    (hc : ContinuousAt S.V (r-S.a)) (hl : S.V (r-S.a) < 2) :
    Offer V (p.price V F r (S.V (r-S.a))) (S.rest e H F x r) := by
  have h : Offer V (p.price V F r (S.V (r-S.a))) (· ∈ p.cut F r (S.V (r-S.a))) :=
    ⟨_,p.cut_open _ _ _,le_rfl,fun _ b => b⟩
  apply (h.pull (k := 1) (n := 0) (by norm_num) (p.shear r)).weaken
  intro Y hy
  have hz : p.move r Y ∈ p.cut F r (S.V (r-S.a)) := by simpa [Law.move] using hy
  have h₁ : Tendsto (@Prod.fst ℝ Tree) (𝓝 (r,Y)) (𝓝 r) := continuousAt_fst.tendsto
  have h₂ := hc.tendsto.comp (h₁.sub_const S.a)
  have h₃ := p.near_move h₁ continuousAt_snd.tendsto
  filter_upwards [h₁.eventually (isOpen_Ioo.eventually_mem hr),
    h₁.eventually (gt_mem_nhds hb),h₂.eventually (gt_mem_nhds hl),
    Law.cut_near hz h₁ h₂ h₃] with q u b w l
  exact low_slot a hm hf u b (room_sub _ _ l.1) (fun _ => ⟨w,l⟩)

lemma plain (hb : r < S.a+1) (hv : S.a+2*S.W < r) (hd : e.A x+3*e.d < r) :
    Offer V (cash V F r) (S.rest e H F x r) := by
  apply ((Offer.cash (V := V) (F := F) (x := r) le_rfl).pull
    (k := 1) (n := 0) (by norm_num) (p.shear r)).weaken
  intro Y hy
  have hz : p.move r Y ∈ room F r := by simpa [Law.move] using hy
  have h₁ : Tendsto (@Prod.fst ℝ Tree) (𝓝 (r,Y)) (𝓝 r) := continuousAt_fst.tendsto
  filter_upwards [h₁.eventually (isOpen_Ioo.eventually_mem hr),
    h₁.eventually (gt_mem_nhds hb),h₁.eventually (lt_mem_nhds hv),
    h₁.eventually (lt_mem_nhds hd),
    room_near hz h₁ (p.near_move h₁ continuousAt_snd.tendsto)] with q u b w d l
  exact low_slot a hm hf u b l (fun h => (h.elim (not_lt.mpr w.le) (not_lt.mpr d.le)).elim)

lemma high (hb : S.a+1+S.W < r)
    (hc : ContinuousAt S.top (r-S.a-1.5)) (hl : S.top (r-S.a-1.5) < 2) :
    Offer V (p.price V F (flip r) (S.top (r-S.a-1.5))) (S.rest e H F x r) := by
  have h : Offer V (p.price V F (flip r) (S.top (r-S.a-1.5)))
      (· ∈ p.cut F (flip r) (S.top (r-S.a-1.5))) :=
    ⟨_,p.cut_open _ _ _,le_rfl,fun _ b => b⟩
  apply (h.pull (k := -2) (n := 1) (by norm_num) (p.shear (flip r))).weaken
  intro Y hy
  have h₁ : Tendsto (@Prod.fst ℝ Tree) (𝓝 (r,Y)) (𝓝 r) := continuousAt_fst.tendsto
  have h₂ := hc.tendsto.comp ((h₁.sub_const S.a).sub_const 1.5)
  have h₃ := (h₁.const_mul 2).const_sub 2
  have h₄ := p.near_move h₃ (continuousAt_snd.tendsto.const_smul (-2:ℤ))
  filter_upwards [h₁.eventually (isOpen_Ioo.eventually_mem hr),
    h₁.eventually (lt_mem_nhds hb),h₂.eventually (gt_mem_nhds hl),
    Law.cut_near hy h₃ h₂ h₄] with q u b w l
  exact high_slot a hm hf u b (room_sub _ _ l.1) (fun _ => ⟨w,l⟩)

lemma upper (hb : S.a+1+S.W < r) (hv : r < S.a+1.5) :
    Offer V (cash V F (flip r)) (S.rest e H F x r) := by
  apply ((Offer.cash (V := V) (F := F) (x := flip r) le_rfl).pull
    (k := -2) (n := 1) (by norm_num) (p.shear (flip r))).weaken
  intro Y hy
  have h₁ : Tendsto (@Prod.fst ℝ Tree) (𝓝 (r,Y)) (𝓝 r) := continuousAt_fst.tendsto
  have h₂ := (h₁.const_mul 2).const_sub 2
  filter_upwards [h₁.eventually (isOpen_Ioo.eventually_mem hr),
    h₁.eventually (lt_mem_nhds hb),h₁.eventually (gt_mem_nhds hv),
    room_near hy h₂ (p.near_move h₂ (continuousAt_snd.tendsto.const_smul (-2:ℤ)))]
    with q u b d l
  exact high_slot a hm hf u b l (fun h => (not_lt.mpr d.le h).elim)

end

lemma divided (a : S.Good e x) (hr : r ∈ Ioo S.a (S.a+S.J))
    (hb : r-S.a-1 ∈ Ioo 0 S.W)
    (hv : ContinuousAt S.V (r-S.a-1))
    (hw : ContinuousAt S.ask (r-S.a-1))
    (hl : ContinuousAt S.last (r-S.a-1)) :
    Offer V (quote V (p.screen H F r (S.V (r-S.a-1)) (S.ask (r-S.a-1)) (S.last (r-S.a-1))))
      (S.rest e H F x r) := by
  refine ⟨_,isOpen_interior,le_rfl,?_⟩
  intro Y hy
  have h₁ : Tendsto (@Prod.fst ℝ Tree) (𝓝 (r,Y)) (𝓝 r) := continuousAt_fst.tendsto
  have h₂ := (h₁.sub_const S.a).sub_const 1
  let k (q : ℝ × Tree) := q.1-S.a-1
  have hm := interior_subset hy
  have hp : ∀ᶠ q : ℝ × Tree in 𝓝 (r,Y),
      q.2 ∈ p.screen H F q.1 (S.V (k q)) (S.ask (k q)) (S.last (k q)) := by
    have ht := (p.screen_open (H := H) (F := F) (ι := ℝ × ℝ × ℝ × ℝ × Tree)
      continuous_fst continuous_snd.fst continuous_snd.snd.fst
      continuous_snd.snd.snd.fst continuous_snd.snd.snd.snd)
    exact (h₁.prodMk_nhds ((hv.tendsto.comp h₂).prodMk_nhds ((hw.tendsto.comp h₂).prodMk_nhds
      ((hl.tendsto.comp h₂).prodMk_nhds continuousAt_snd.tendsto)))).eventually
        (ht.eventually_mem hm)
  filter_upwards [h₁.eventually (isOpen_Ioo.eventually_mem hr),
    h₂.eventually (isOpen_Ioo.eventually_mem hb),hp] with q t u b
  exact divided_slot a t u b

end
end Shannon.Row.Frame
