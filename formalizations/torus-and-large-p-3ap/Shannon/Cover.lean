module

public import Shannon.Margins

@[expose] public section

/-! # Extending finitely many comparisons to every long row -/

namespace Shannon
open Set Alphabet Shannon.Tree

lemma Edge.exists_interval {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    ∃ i < n, ∃ v ∈ Icc (0:ℝ) 1, w = (Edge.subinterval n i).eval v := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : ∀ k, w ≤ (k+1:ℕ)/(n:ℝ) →
      ∃ i ≤ k, w ∈ Icc ((i:ℝ)/n) ((i+1:ℕ)/(n:ℝ)) := by
    intro k hk
    induction k with
    | zero => exact ⟨0,le_rfl,by simpa using hw.1,hk⟩
    | succ k ih =>
      rcases le_total w ((k+1:ℕ)/(n:ℝ)) with a|a
      · obtain ⟨i,hi,hu⟩ := ih a; exact ⟨i,Nat.le_succ_of_le hi,hu⟩
      exact ⟨k+1,le_rfl,a,hk⟩
  obtain ⟨i,hi,hu⟩ := h (n-1) (by rw [Nat.sub_add_cancel hn,div_self hp.ne']; exact hw.2)
  obtain ⟨v,hv,hz⟩ := exists_blend hu
  exact ⟨i,by omega,v,hv,by simpa [Edge.eval,Edge.subinterval] using hz⟩

namespace Row
abbrev Margins := ℕ → Margin

def slab (A : Register) (grow : Bool) (R : Ramp) (n : ℕ) (T : Totals) (M : Margins) :=
  R.geometry A.p && decide (0 < n) &&
    scan (fun i => (M i).verify A (R.restrict (Edge.subinterval n i)) (T i) grow) n

noncomputable section
variable [regime : Policy] (A : Register) (joint grow : Bool) (l r : Exact)

def Cover :=
  ∀ D : Stage A, (joint = false → regime.split) → (grow = false → D.s = 1) →
  ∀ x ∈ Icc l.real r.real, D.a*(D.bid.request x+D.bid.ε) ≤ quote D.V (D.F x)

namespace Cover
variable {A joint grow l r} {R : Ramp} {n : ℕ} {T : Totals} {M : Margins}

lemma part (g : Batch.Earns A joint R n 0 R.W T) (h : slab A grow R n T M) :
    Cover A joint grow R.x.l R.x.r := by
  simp only [slab,Bool.and_eq_true,decide_eq_true_eq,scan_iff] at h
  intro D mode hs x hx
  obtain ⟨w,hw,rfl⟩ := exists_blend hx
  obtain ⟨i,hi,v,hv,rfl⟩ := Edge.exists_interval h.1.2 hw
  let I := Edge.subinterval n i
  have hy := Edge.within (Edge.unit_interval hi) hv
  have d : ((R.restrict I).atRow v).Fits D.law := by
    rw [Ramp.at_restrict]; exact Ramp.fits D.ok.params hy h.1.1
  change D.a*(D.bid.request (R.x.eval (I.eval v))+D.bid.ε) ≤ quote D.V (D.F (R.x.eval (I.eval v)))
  rw [← Edge.eval_restrict]
  refine Margin.bound (R := R.restrict I) D hv d (h.2 i hi) hs ?_
  have hg := g D mode i hi v hv (Ramp.fits D.ok.params hy h.1.1)
  revert d
  change ∀ d : ((R.restrict I).atRow v).Fits D.law,
    D.a/(2*A.p.c.real)*(T i).eval v D.s ≤
    (D.stream d R.m.real).pay ((R.restrict I).lo.eval v) ((R.restrict I).hi.eval v)
  rw [Ramp.at_restrict]
  intro d
  simpa [Ramp.hi,Ramp.lo,Ramp.restrict,I] using hg

lemma join {m z : Exact} (a : Cover A joint grow l m) (b : Cover A joint grow z r)
    (h : Exact.le z m) : Cover A joint grow l r := by
  intro D mode hs x hx
  rcases le_total x m.real with g|g
  · exact a D mode hs _ ⟨hx.1,g⟩
  exact b D mode hs _ ⟨((Exact.le_iff _ _).mp h).trans g,hx.2⟩

def ends (A : Register) (l r : Exact) :=
  Exact.le (A.p.L l) 1 && Exact.le l r && Exact.le 1 (A.T.atValue r)

lemma all (g : Cover A joint grow l r) (h : ends A l r)
    (D : Stage A) (mode : joint = false → regime.split) (hs : grow = false → D.s = 1)
    (x : ℝ) (hx : 1 < D.law.L x) :
    D.a*(D.bid.request x+D.bid.ε) ≤ quote D.V (D.F x) := by
  simp only [ends,Bool.and_eq_true,Exact.le_iff,D.ok.table.toValid.atValue] at h
  have hl : D.law.L l.real ≤ 1 := by
    simpa [Stage.law,Params.Proper.law,Law.L,Law.b,Law.A,Law.β] using h.1.1
  rcases le_total x r.real with hr|hr
  · have he : l.real ≤ x := le_of_not_gt fun e => hx.not_ge ((D.law.L_mono e.le).trans hl)
    exact g D mode hs x ⟨he,hr⟩
  have hu : A.T.spline.val x ≤ A.T.spline.val r.real :=
    (D.ok.table.inc.bounds x).2.trans (D.ok.top.le.trans (by simpa using h.2))
  apply le_trans _ ((g D mode hs _ ⟨h.1.2,le_rfl⟩).trans (quote_mono _ (D.context.mono hr)))
  apply mul_le_mul_of_nonneg_left _ D.ha.1.le
  apply add_le_add_left
  exact add_le_add (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (zero_le_one.trans D.hs.1) D.ok.params.tp.1.le))
    (mul_le_mul_of_nonneg_left (bonus_anti hr) (sub_nonneg.mpr D.hs.1))

end Cover
end
end Row
end Shannon
