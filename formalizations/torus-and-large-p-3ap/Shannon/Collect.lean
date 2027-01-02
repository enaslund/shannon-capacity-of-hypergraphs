module

public import Shannon.Revenue

@[expose] public section

/-! # Total revenue from a range of divided letters -/

namespace Shannon
open Set

namespace Stream

variable (G : Stream) {a s v : ℝ} {l r : Edge} {P : Curve} {f : ℝ → ℝ}

lemma collect (ha : 0 ≤ a) (hs : 0 ≤ s) (hv : v ∈ Icc (0:ℝ) 1)
    (hl : l.eval v ≤ r.eval v) (hf : Continuous f) (c : ℝ)
    (h : ∀ u ∈ Ioo (0:ℝ) 1, l.eval v < r.eval v →
      a*(s*f u-c) ≤ G ((l.tile r).eval v u)) (hp : P.eval v ≤ mean f) :
    a*(s*(P.byLength (r-l)).eval v - (r.eval v - l.eval v)*c) ≤ G.pay (l.eval v) (r.eval v) := by
  have he := P.eval_length (r-l) hv
  rw [Edge.eval_sub] at he
  refine le_trans ?_ (G.segment (f := fun u => a*(s*f u-c)) (by fun_prop) hl
    (fun u hu ht => by simpa using h u hu ht))
  rw [mean.mul,mean.sub (by fun_prop) continuous_const,mean.mul,mean.constant]
  have hx := mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hl))) hs
  apply (mul_le_mul_of_nonneg_left (sub_le_sub hx (le_refl _)) ha).trans_eq
  ring

lemma twice {p b e : ℝ} (ha : 0 ≤ a) (hs : 1 ≤ s) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hp : a*(s^2*p-(s-1)*e) ≤ b) :
    a*((2*s-1)*p-(s-1)*e) ≤ b := by
  rcases le_total 0 p with ht|ht
  · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) ha) hp
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s-1)]) ht
  exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (by linarith) ht).trans
      (mul_nonneg (sub_nonneg.mpr hs) he)))).trans hb

lemma doubled (ha : 0 ≤ a) (hs : 1 ≤ s) (hv : v ∈ Icc (0:ℝ) 1)
    (hl : l.eval v ≤ r.eval v) (hf : Continuous f)
    (h : ∀ u ∈ Ioo (0:ℝ) 1, l.eval v < r.eval v →
      a*(s^2*f u) ≤ G ((l.tile r).eval v u)) (hp : P.eval v ≤ mean f) :
    a*(Revenue.doubled (P.byLength (r-l))).eval v s ≤ G.pay (l.eval v) (r.eval v) := by
  apply (mul_le_mul_of_nonneg_left (Revenue.eval_doubled _ hv hs) ha).trans
  have hh (u) (hu : u ∈ Ioo (0:ℝ) 1) (hr : l.eval v < r.eval v) :
      a*((2*s-1)*f u-0) ≤ G ((l.tile r).eval v u) := by
    rw [← mul_zero (s-1)]
    exact twice ha hs le_rfl (G.pos _) (by simpa using h u hu hr)
  simpa using G.collect ha (show 0 ≤ 2*s-1 by linarith) hv hl hf 0 hh hp

end Stream

namespace Row.Settlement
variable (D : Settlement) (w : Edge) (B : Book) (y : Face)

def cap := max 0 D.exits.upper
def plain : Revenue := ⟨D.price.avg.byLength w,-(w.top*D.cap)⟩
def charged : Revenue :=
  let P := (D.price.charge B y).byLength w
  ⟨P,P.bottom-w.top*(D.cap/B.p.t)⟩

noncomputable section
variable {a v u s : ℝ} {l r : Edge} {B y} (G : Stream)
    (ha : 0 ≤ a) (hs : 1 ≤ s) (hv : v ∈ Icc (0:ℝ) 1) (hl : l.eval v ≤ r.eval v)

lemma cap_pos : 0 ≤ D.cap.real := by simp [cap]

lemma exit_le (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    D.exits.eval v u ≤ D.cap.real := by
  rw [cap,Exact.real_max]
  exact (D.exits.top hv hu).trans (le_max_right _ _)

include hv hl hs ha

lemma clear
    (h : ∀ u ∈ Ioo (0:ℝ) 1, l.eval v < r.eval v →
      a*D.due v u s ≤ G ((l.tile r).eval v u)) :
    a*(D.plain (r-l)).eval v s ≤ G.pay (l.eval v) (r.eval v) := by
  have he := G.collect ha (zero_le_one.trans hs) hv hl (D.price.continuous v)
    ((s-1)*D.cap.real) (fun u hu hr => le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (D.exit_le hv (Ioo_subset_Icc_self hu))
        (sub_nonneg.mpr hs))) ha) (h u hu hr)) (D.price.eval_avg v).le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) he
  have ht := (r-l).upper hv
  rw [Edge.eval_sub] at ht
  simp only [plain,Revenue.eval,Exact.real_neg,Exact.real_mul]
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg (sub_nonneg.mpr hs) D.cap_pos)]

lemma bill (b : B.Sound) (st : s ≤ 1/B.p.t.real) (hp : D.price.check)
    (hy : (Face.const (-1/2)).lt y)
    (h : ∀ u ∈ Ioo (0:ℝ) 1, l.eval v < r.eval v →
      s*B.aux (y.eval v u)*(a*D.due v u s) ≤ G ((l.tile r).eval v u)) :
    a*(D.charged (r-l) B y).eval v s ≤ G.pay (l.eval v) (r.eval v) := by
  let z := D.cap.real/B.p.t.real
  have hz : 0 ≤ z := div_nonneg D.cap_pos b.params.tp.1.le
  have hc : Continuous fun u => D.price.eval v u * B.aux (y.eval v u) := by
    unfold Book.aux; fun_prop
  have he : ∀ u ∈ Ioo (0:ℝ) 1, l.eval v < r.eval v →
      a*((2*s-1)*(D.price.eval v u * B.aux (y.eval v u))-(s-1)*z) ≤
        G ((l.tile r).eval v u) := by
    intro u hu hl
    apply Stream.twice ha hs hz (G.pos _)
    have hb := b.aux_bounds (y.eval v u)
    have hx := zero_le_one.trans hs
    have hh : s*B.aux (y.eval v u)*D.exits.eval v u ≤ z := by
      refine (mul_le_mul_of_nonneg_left (D.exit_le hv (Ioo_subset_Icc_self hu))
        (mul_nonneg hx hb.1)).trans ?_
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hx hb.2).trans st)
        D.cap_pos).trans_eq (by unfold z; ring)
    have hk := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs)) ha
    refine le_trans ?_ (h u hu hl)
    unfold due
    linarith only [hk]
  have ht := G.collect ha (show 0 ≤ 2*s-1 by linarith) hv hl hc ((s-1)*z) he
    (D.price.bill b hp hy hv)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) ht
  have h₁ := (r-l).upper hv
  rw [Edge.eval_sub] at h₁
  have h₂ := (D.price.charge B y |>.byLength (r-l)).lower hv
  simp only [charged,Revenue.eval,Exact.real_sub,Exact.real_mul,Exact.real_div]
  change _ + _ * (_ - _ * z) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sub_nonneg.mpr hs) hz)]

end
end Row.Settlement
end Shannon
