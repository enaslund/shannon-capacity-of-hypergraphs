module

public import Shannon.Ramp

@[expose] public section

/-!
# The data for one comparison

On the second pass part of the revenue from paying twice is
reinvested on the ordinary interval. Two initial intervals suffice.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Filter Topology Alphabet Shannon.Tree

def initialPart (k y : ℝ) := if y ≤ k then (1:ℝ) else 0

def bonus : Book.Raise where
  fn x := 0.0073*initialPart (-0.0611) x + 0.0214*initialPart 0.22 x
  small x := by unfold initialPart; split_ifs <;> norm_num
  stays x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    change y < x at hy
    unfold initialPart
    split_ifs <;> linarith

structure Stage [regime : Policy] (A : Register) where
  ok : A.Sound
  V : Prices
  H : Family
  F : Family
  s : ℝ
  a : ℝ
  hs : s ∈ Icc (1:ℝ) (1/A.p.t.real)
  ha : a ∈ Ioc (0:ℝ) 1
  context : ((ok.toSound.pattern bonus).bid hs.1).Context V H F
  backed : ((ok.toSound.pattern bonus).bid hs.1).Backed V F a
  twin : ∀ y, -0.5 < y → s*A.J.val y ≤ testPrice V H true y

namespace Stage
variable [regime : Policy] {A : Register} (D : Stage A)

abbrev law := D.ok.params.law
abbrev pattern := D.ok.toSound.pattern bonus
abbrev bid := D.pattern.bid D.hs.1
abbrev rate := D.ok.rates

lemma funds : Funds D.V D.H D.F D.rate D.a D.s :=
  ⟨D.ha,D.hs.1,D.context.aux_mono,D.context.mono,D.context.funded,D.twin,
    fun x hx => by
      have he := D.backed.plain D.ha.1.le hx
      change D.a*(D.s*(A.p.t.real*A.T.spline.val x)) ≤ _
      rw [← mul_assoc D.s]
      exact he⟩

include D in
lemma cp : 0 < A.p.c.real := D.ok.params.cp

variable {S : Shape ℝ} {m : ℝ}

def stream (d : S.Fits D.law) (m) :=
  (d.frame m).income D.V D.law D.H D.F S.x (D.law.charge D.H S.x)

lemma upper (d : S.Fits D.law) (m) :
    (D.stream d m).pay S.a (S.a+S.J) ≤ A.p.c.real*quote D.V (D.F S.x) := by
  have hh : (d.frame m).row D.law D.H D.F S.x (D.law.charge D.H S.x) ⊆ D.F S.x := by
    refine Set.Subset.trans (Frame.sub_step (d.good m).low le_rfl fun _ _ => id) ?_
    exact (congrFun D.context.fixed S.x).symm.subset
  have hl : S.a ≤ S.a+S.J := by linarith [d.size,d.division]
  have hu : S.a+S.J ≤ S.a+2 := by linarith [d.wide,d.cap]
  exact (Frame.income_le D.V D.context.aux_safe D.context.safe hl hu).trans
    (mul_le_mul D.context.upper (quote_mono _ hh) (quote_bounds _ _).1 D.cp.le)

variable {D} {r b : ℝ} {d : S.Fits D.law}

def Payable (D : Stage A) (d : S.Fits D.law) (m r b : ℝ) :=
  ∃ t : ℝ, b ≤ t ∧ Offer D.V t ((d.frame m).rest D.law D.H D.F S.x r)

lemma Payable.lower (h : D.Payable d m r b) {c} (hc : c ≤ b) :
    D.Payable d m r c := by
  obtain ⟨t,ht,hu⟩ := h; exact ⟨t,hc.trans ht,hu⟩

lemma Payable.free (h : D.Payable d m r b) (hr : r < D.law.b S.x-3*D.law.D) :
    b ≤ D.stream d m r := by
  obtain ⟨t,ht,hu⟩ := h
  have he : Offer D.V 1 (Frame.attached (D.law.charge D.H S.x) r) :=
    Offer.free fun _ => Frame.attached_single fun k => by linarith
  exact ht.trans (by simpa [stream] using Frame.receive D.V zero_le_one he hu)

lemma Payable.charged (h : D.Payable d m r b) (hr : -0.5 < D.law.firstFee S.x r) :
    D.s*A.aux (D.law.firstFee S.x r)*b ≤ D.stream d m r := by
  obtain ⟨t,ht,hu⟩ := h
  have he := (D.context.paid hr).weaken fun _ => Frame.attached_single
  have hp := D.bid.ap (D.law.firstFee S.x r)
  exact (mul_le_mul_of_nonneg_left ht hp).trans (Frame.receive D.V hp he hu)

end Stage
end
end Shannon.Row
