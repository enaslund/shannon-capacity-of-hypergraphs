module

public import Shannon.ChargePay

@[expose] public section

/-! # Reading an ordinary or upper portion -/

namespace Shannon.Row
noncomputable section
open Set Filter Topology Alphabet Shannon.Tree

lemma Law.price_mono [regime : Policy] (p : Law) (V : Prices) (F : Family) (q) :
    Monotone (p.price V F q) := by
  intro w v h
  apply budget.mono V (p.cut_open F q w) (p.cut_open F q v)
  rintro X ⟨e,r,hr,hx⟩
  exact ⟨e,r,⟨by linarith [hr.1],hr.2⟩,hx⟩

lemma Shape.top_near {S : Shape ℝ} {t} (p : Law) (m) (ht : t ≠ S.ν) :
    ContinuousAt (S.top p m) t := by
  have hc (a : ℝ) : ContinuousAt (fun z => p.C-2*S.V p m z+a) t := by fun_prop
  rcases lt_or_gt_of_ne ht with h|h
  · apply (hc 0.15).congr
    filter_upwards [gt_mem_nhds h] with q hq
    rw [Shape.top,ite_eq_left hq]
  apply (hc 0).congr
  filter_upwards [lt_mem_nhds h] with q hq
  rw [Shape.top,ite_eq_right hq.not_gt]

namespace Stage
variable [regime : Policy] {A : Register} (D : Stage A)
    {S : Shape ℝ} {m q r w : ℝ} {b : Bool}

def amount (b : Bool) (q w : ℝ) :=
  if b then D.a*D.bid.cost q (D.law.lost q w) else D.a*D.bid.request q

def Enough (b : Bool) (q w t : ℝ) :=
  if b then D.law.L q ≤ 1 ∧ 3*D.law.D < w ∧ w ≤ t else D.law.L q ≤ t

lemma restricted {t : ℝ} (hq : -0.5 < q) (ht : D.Enough b q w t) :
    D.amount b q w ≤ D.law.price D.V D.F q t := by
  unfold Enough at ht
  unfold amount
  split
  · rename_i hb
    rw [ite_eq_left hb] at ht
    exact (D.backed.cut D.context ⟨hq,ht.1⟩ ht.2.1).trans
      (D.law.price_mono _ _ _ ht.2.2)
  rename_i hb
  rw [ite_eq_right hb] at ht
  rw [D.law.price_of_full _ _ _ _ _ D.context.fixed ht]
  exact D.backed.ordinary _ hq

variable {D}

lemma low (d : S.Fits D.law) (hr : q ∈ Ioo S.a (S.a+1))
    (ht : D.Enough b q w (S.V D.law m (q-S.a))) :
    D.Payable d m q (D.amount b q w) := by
  have he : q ∈ Ioo (d.frame m).a ((d.frame m).a+(d.frame m).J) :=
    ⟨hr.1,by change q < S.a+S.J; linarith [hr.2,d.division,d.size]⟩
  have h₀ := d.lo.trans hr.1
  have h₁ : S.V D.law m (q-S.a) ≤ D.law.L q := by
    unfold Shape.V
    simp
  by_cases hv : S.V D.law m (q-S.a) < 2
  · exact ⟨_,D.restricted h₀ ht,Frame.ordinary (S := d.frame m) (r := q) (H := D.H) (F := D.F) D.V (d.good m) D.context.aux_mono
      D.context.fixed he hr.2 (S.continuous_V _ _).continuousAt hv⟩
  have hc : 2 ≤ D.law.L q := (not_lt.mp hv).trans h₁
  have hl : S.a+2*S.W < q := lt_of_not_ge fun k =>
    hc.not_gt ((D.law.L_mono k).trans_lt d.stop)
  have hi : D.law.A S.x+3*D.law.d < q := lt_of_not_ge fun k =>
    (by linarith [(D.law.L_mono k).trans d.initial])
  exact ⟨_,(D.restricted h₀ ht).trans (D.law.price_le _ _ _ _),
    Frame.plain (S := d.frame m) (r := q) (H := D.H) (F := D.F) D.V (d.good m) D.context.aux_mono D.context.fixed he hr.2 hl hi⟩

lemma upper_full (d : S.Fits D.law) (hr : r ∈ Ioo (S.a+1+S.W) (S.a+S.J))
    (hq : -0.5 < flip r) (hv : r < S.a+1.5) :
    D.Payable d m r (D.amount false (flip r) w) :=
  ⟨_,D.backed.ordinary _ hq,Frame.upper (S := d.frame m) (r := r) (H := D.H) (F := D.F) D.V (d.good m) D.context.aux_mono D.context.fixed
    ⟨by change S.a < r; linarith [hr.1,d.size],hr.2⟩ hr.1 hv⟩

lemma high (d : S.Fits D.law) (hr : r ∈ Ioo (S.a+1+S.W) (S.a+S.J))
    (hq : -0.5 < flip r) (hv : r-S.a-1.5 ≠ S.ν)
    (hu : S.top D.law m (r-S.a-1.5) < 2)
    (ht : D.Enough b (flip r) w (S.top D.law m (r-S.a-1.5))) :
    D.Payable d m r (D.amount b (flip r) w) :=
  ⟨_,D.restricted hq ht,Frame.high (S := d.frame m) (r := r) (H := D.H) (F := D.F) D.V (d.good m) D.context.aux_mono D.context.fixed
    ⟨by change S.a < r; linarith [hr.1,d.size],hr.2⟩ hr.1 (Shape.top_near D.law m hv) hu⟩

lemma amount_eq (D : Stage A) (P : Portion) (v u) :
    D.amount P.cut (P.x.eval v u) (P.w.eval v u) =
      D.a*(D.s*A.p.t.real*P.value D.ok.toSound v u+(D.s-1)*bonus.fn (P.x.eval v u)) := by
  simp only [amount,Bid.cost,Bid.request,bid,pattern,Pattern.bid,Book.Sound.pattern,
    Portion.value,Portion.tax]
  split <;> ring

end Stage
end
end Shannon.Row
