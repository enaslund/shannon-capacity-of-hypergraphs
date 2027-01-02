module

public import Shannon.Columns

@[expose] public section

/-!
# Comparisons of first letters

A frame is shared by all the paths being compared. This permits
a pair of different inputs to be counted at the same reading.
Only the sum exclusions on the continuations are used here.
-/

namespace Shannon.Row
noncomputable section
open Set Shannon.Tree

structure Frame (p : Law) where
  a : ℝ
  J : ℝ
  W : ℝ
  V : ℝ → ℝ
  top : ℝ → ℝ
  ask : ℝ → ℝ
  last : ℝ → ℝ
  pos : 0 ≤ W
  size : 2*W ≤ 1
  wide : 2*(J-1.5) ≤ W
  concave : ∀ x y w, 0 < x → 0 < y → w < W → x+y=2*w → V x+V y ≤ 2*V w
  short : ∀ x y w, 0 < x → 0 < y → w < W → x+y=2*w →
    p.L (a+x)-1 ≤ 0 ∨ p.L (a+x)-1 + V y ≤ last w
  start : ∀ x, x ∈ Ioo 0 W → p.L (a+x) ≤ 1
  ends : ∀ x w v, 0 < x → 0 < w → v < J-1.5 → x+w=2*v → V x + top v ≤ ask w

namespace Frame
variable {p : Law} (S : Frame p) (H F : Family)

def Low (r : ℝ) (X : Tree) :=
  r < S.a + 1 ∧ p.move r X ∈ F r ∧
  (r-S.a < 2*S.W → p.Stop H F r (S.V (r-S.a)) (p.L r-1) (p.move r X))

def Double (r : ℝ) (X : Tree) :=
  let w := r-S.a-1
  w ∈ Ioo 0 S.W ∧
    p.Guards H F (flip r) (2*S.V w) (S.last w) (p.move (flip r) ((-2:ℤ) • X)) ∧
    (w < 2*(S.J-1.5) → p.Covers H F r (S.ask w) (p.move r X))

def High (r : ℝ) (X : Tree) :=
  S.a+1+S.W < r ∧
    p.move (flip r) ((-2:ℤ) • X) ∈ F (flip r) ∧
    (S.a+1.5 < r → p.Leg H F (flip r) (S.top (r-S.a-1.5)) (p.move (flip r) ((-2:ℤ) • X)))

structure Slot (r : ℝ) (X : Tree) : Prop where
  range : r ∈ Ioo S.a (S.a+S.J)
  cases : S.Low H F r X ∨ S.Double H F r X ∨ S.High H F r X

def strip : Set (UnitAddCircle × Tree × Tree) :=
  {x | ∃ r, angle r = x.1 ∧ S.Slot H F r x.2.2}

variable {S H F} {r s t : ℝ} {X Y Z : Tree}

lemma Slot.low (h : S.Slot H F r X) (hr : r ≤ S.a + 1) : S.Low H F r X := by
  rcases h.cases with a|a|a
  · exact a
  · linarith [a.1.1]
  · linarith [a.1,S.pos]

lemma Slot.left (h : S.Slot H F r X) (hr : r-S.a < S.W) :
    p.Leg H F r (S.V (r-S.a)) (p.move r X) := by
  have hl := h.low (by linarith [S.size])
  apply (hl.2.2 (by linarith [S.pos])).leg
  have ht := S.start (r-S.a) ⟨by linarith [h.range.1],hr⟩
  rw [add_sub_cancel] at ht
  linarith

lemma earlier_mid (hh : Safe H) (hf : Safe F)
    (ha : S.Slot H F r X) (hb : S.Slot H F s Y) (hc : S.Double H F t Z)
    (e : 2*t-r-s=2) : X+Y ≠ Z+Z := by
  intro h
  have hr := ha.range.1
  have hs := hb.range.1
  have hw := hc.1.2
  have hq : r+s+flip t = 0 := by unfold flip; linarith
  have hm : X+Y+(-2:ℤ) • Z = 0 := by rw [h,neg_smul,two_zsmul,add_neg_cancel]
  have al := (ha.low (by linarith [S.size])).2.2 (by linarith)
  have bl := (hb.low (by linarith [S.size])).2.2 (by linarith)
  have hx : 0 < r-S.a := sub_pos.mpr hr
  have hy : 0 < s-S.a := sub_pos.mpr hs
  have hu := S.short _ _ _ hx hy hw (by linarith)
  have hv := S.short _ _ _ hy hx hw (by linarith)
  rw [add_sub_cancel] at hu hv
  exact Law.rebut' hh hf al bl hc.2.1 hq (S.concave _ _ _ hx hy hw (by linarith)) hu hv
    (p.move_sum hq hm)

lemma earlier_end (hh : Safe H) (hf : Safe F)
    (ha : S.Slot H F r X) (hb : S.Slot H F s Y) (hc : S.High H F t Z)
    (ht : t < S.a+S.J) (hr : S.a+1 < r) (e : 2*t-r-s=2) : X+Y ≠ Z+Z := by
  intro h
  have hs := hb.range.1
  have hd : S.Double H F r X := by
    rcases ha.cases with a|a|a
    · linarith [a.1]
    · exact a
    · linarith [a.1,S.wide]
  have hq : s+flip t+r = 0 := by unfold flip; linarith
  have hm : Y+(-2:ℤ) • Z+X=0 := by rw [add_right_comm,add_comm Y,h,neg_smul,two_zsmul,add_neg_cancel]
  exact Law.rebut hh hf (hb.left (by linarith [S.wide])) (hc.2.2 (by linarith))
    (hd.2.2 (by linarith)) hq (S.ends _ _ _ (by linarith) (by linarith)
      (by linarith) (by linarith)) (p.move_sum hq hm)

theorem earlier (hh : Safe H) (hf : Safe F)
    (ha : S.Slot H F r X) (hb : S.Slot H F s Y) (hc : S.Slot H F t Z)
    (e : 2*t-r-s=2) : X+Y ≠ Z+Z := by
  rcases hc.cases with h|h|h
  · linarith [h.1,ha.range.1,hb.range.1]
  · exact earlier_mid hh hf ha hb h e
  by_cases hx : S.a+1 < r
  · exact earlier_end hh hf ha hb h hc.range.2 hx e
  by_cases hy : S.a+1 < s
  · rw [add_comm X]
    exact earlier_end hh hf hb ha h hc.range.2 hy (by linarith)
  intro he
  have hm : X+Y+(-2:ℤ) • Z=0 := by rw [he,neg_smul,two_zsmul,add_neg_cancel]
  have hq : r+s+flip t=0 := by unfold flip; linarith
  exact hf (ha.low (not_lt.mp hx)).2.1 (hb.low (not_lt.mp hy)).2.1 h.2.1 hq.le (p.move_sum hq hm)

theorem compare (hh : Safe H) (hf : Safe F)
    {x y z : UnitAddCircle × Tree × Tree} (h : inside (S.strip H F) x y z) :
    2*rep S.a y.1 ≤ rep S.a x.1 + rep S.a z.1 ∧
    (rep S.a x.1 = rep S.a y.1 → x.1 = y.1) := by
  obtain ⟨⟨r,hr,a⟩,⟨t,ht,c⟩,⟨s,hs,b⟩,he⟩ := h
  have hl : S.J < 2 := by linarith [S.wide,S.size]
  rw [←hr,←ht,←hs,rep_angle ⟨a.range.1,by linarith [a.range.2]⟩,
    rep_angle ⟨c.range.1,by linarith [c.range.2]⟩,
    rep_angle ⟨b.range.1,by linarith [b.range.2]⟩]
  refine ⟨?_,fun e => congrArg _ e⟩
  by_contra! h
  have hu : angle r + angle s = angle t + angle t := by
    rw [hr,hs,ht]
    exact congrArg Prod.fst he
  have hh' : angle (2*t-r-s) = 0 := by
    rw [show 2*t-r-s=t+t-(r+s) by ring,map_sub,map_add,map_add,hu,sub_self]
  have ew := angle_wrap (by linarith)
    (by linarith [a.range.1,b.range.1,c.range.2]) hh'
  exact earlier hh hf a b c ew (congrArg (fun x => x.2.2) he)

end Frame
end
end Shannon.Row
