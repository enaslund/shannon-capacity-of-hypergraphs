module

public import Shannon.RebateSlope

@[expose] public section

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Rebate Law

namespace Law

variable (p : Law)

lemma mix_A (v x y) : p.A (blend v x y) = blend v (p.A x) (p.A y) := by
  unfold A blend; ring

lemma mix_b (v x y) : p.b (blend v x y) = blend v (p.b x) (p.b y) := by
  unfold b blend; ring

lemma mix_M (v x y) : p.M (blend v x y) = blend v (p.M x) (p.M y) := by
  unfold M L b A Φ blend; ring

lemma mix_L (v x y) : p.L (blend v x y) = blend v (p.L x) (p.L y) := by
  rw [L,mix_A,mix_b,← blend_sub]; rfl

lemma mix_Φ (v x y r s) :
    p.Φ (blend v x y) (blend v r s) = blend v (p.Φ x r) (p.Φ y s) := by
  unfold Φ blend; ring

lemma mix_lost {v} (hv : v ∈ Icc (0:ℝ) 1) (x y r s) :
    p.lost (blend v x y) (blend v r s) ≤ blend v (p.lost x r) (p.lost y s) := by
  rw [lost,mix_L,← blend_sub]
  apply max_le _ (blend_le hv (le_max_right _ _) (le_max_right _ _))
  simpa using blend_le hv (le_max_left 0 (p.L x-r)) (le_max_left 0 (p.L y-s))

end Law

namespace Rebate

def residue (R : Rebate) (p : Law) (x l : ℝ) :=
  max (R.finish x) (p.M x-p.slope*l)

structure Smooth (R : Rebate) (p : Law) : Prop where
  regular : R.Regular
  slope : p.slope ∈ Icc (1:ℝ) 1.4
  base : ∀ x ∈ inputs, R.finish x ∈ widths
  top : ∀ x ∈ inputs, p.M x ∈ widths
  order : ∀ x ∈ inputs, R.finish x ≤ p.M x
  diff : ∀ x y, |p.M y-p.M x| ≤ 0.4*|y-x|

variable {R : Rebate} {p : Law} {x y v l u : ℝ}

namespace Smooth

variable (h : R.Smooth p)
include h

lemma pos : 0 < p.slope := zero_lt_one.trans_le h.slope.1

lemma at_stop (hx : x ∈ inputs) :
    R.stop p x = R.limit p x :=
  max_eq_right (div_nonneg (sub_nonneg.mpr (h.order x hx)) h.pos.le)

lemma right (hx : x ∈ inputs) (l) :
    p.M x-p.slope*min l (R.stop p x) = R.residue p x l := by
  have hh : p.M x-p.slope*R.stop p x = R.finish x := by
    rw [h.at_stop hx,limit,mul_div_cancel₀ _ h.pos.ne',sub_sub_cancel]
  rw [residue,mul_min_of_nonneg _ _ h.pos.le,show ∀ a b c : ℝ,
    a - min b c = max (a-b) (a-c) from fun a b c => by
      simp only [min_def,max_def]; split_ifs <;> linarith,hh,max_comm]

lemma mem (hx : x ∈ inputs) (hl : 0 ≤ l) : R.residue p x l ∈ widths :=
  ⟨(h.base _ hx).1.trans (le_max_left _ _),max_le (h.base _ hx).2
    ((sub_le_self _ (mul_nonneg h.pos.le hl)).trans (h.top _ hx).2)⟩

lemma credit_eq (hx : x ∈ inputs) (l) : R.credit p x l =
    (R.primitive x (p.M x) - R.primitive x (R.residue p x l))/p.slope := by
  rw [credit,h.right hx]

omit h in
lemma convex (R : Rebate) (p : Law) (hv : v ∈ Icc (0:ℝ) 1) (x y l u) :
    R.residue p (blend v x y) (blend v l u) ≤
      blend v (R.residue p x l) (R.residue p y u) := by
  unfold residue
  rw [p.mix_M,←blend_mul,←blend_sub,show R.finish (blend v x y) =
    blend v (R.finish x) (R.finish y) by unfold finish blend; ring]
  exact max_le (blend_le hv (le_max_left _ _) (le_max_left _ _))
    (blend_le hv (le_max_right _ _) (le_max_right _ _))

lemma chord (hv : v ∈ Icc (0:ℝ) 1) (hx : x ∈ inputs) (hy : y ∈ inputs)
    (hl : 0 ≤ l) (hu : 0 ≤ u) :
    blend v (R.credit p x l) (R.credit p y u) ≤
      R.credit p (blend v x y) (blend v l u)+0.216*spread v x y := by
  have hz := blend_mem hv hx hy
  have hm := blend_mem hv (h.mem hx hl) (h.mem hy hu)
  have hk := h.mem hz (show 0 ≤ blend v l u by simpa using blend_le hv hl hu)
  have hp := (h.regular.difference hz hk hm (convex R p hv _ _ _ _)).1
  have hd := h.regular.lower hv hx hy (h.mem hx hl) (h.mem hy hu)
  have ha := h.regular.upper hv hx hy (h.top _ hx) (h.top _ hy) (h.diff _ _)
  rw [h.credit_eq hx,h.credit_eq hy,h.credit_eq hz,p.mix_M,
    show ∀ a b : ℝ, blend v (a/p.slope) (b/p.slope) =
      blend v a b/p.slope from fun _ _ => by unfold blend; ring,
    blend_sub,← sub_le_iff_le_add',← sub_div,div_le_iff₀ h.pos]
  linarith only [hp,hd,ha,mul_le_mul_of_nonneg_right h.slope.1 (spread_pos hv x y)]

lemma credit_step (hx : x ∈ inputs) (hl : 0 ≤ l) (hu : l ≤ u) :
    R.credit p x u-R.credit p x l ∈ Icc 0 (0.18*(u-l)) := by
  have hmin := min_le_min hu (le_refl (R.stop p x))
  have hmax : min u (R.stop p x) - min l (R.stop p x) ≤ u-l := by
    simp only [min_def]; split_ifs <;> linarith
  have hre : R.residue p x u ≤ R.residue p x l := by
    rw [← h.right hx,← h.right hx]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hmin h.pos.le) _
  obtain ⟨a,b⟩ := h.regular.difference hx (h.mem hx (hl.trans hu)) (h.mem hx hl) hre
  rw [h.credit_eq hx,h.credit_eq hx,← sub_div,mem_Icc,le_div_iff₀ h.pos,div_le_iff₀ h.pos]
  rw [← h.right hx,← h.right hx] at a b ⊢
  exact ⟨by linarith,by linarith only [b,mul_le_mul_of_nonneg_left hmax h.pos.le]⟩

end Smooth

structure Control (R : Rebate) (p : Law) (F : Spline) (c : ℝ) extends R.Smooth p where
  scale : 1 ≤ c
  g : p.g ≤ 0.25
  lip : F.Steepness 1.3
  inc : F.Increasing
  fee : ∀ x ∈ inputs, 0.18 ≤ F.val (p.A x)

namespace Control
variable {F : Spline} {c : ℝ} (h : R.Control p F c)
include h

lemma pos : 0 < c := zero_lt_one.trans_le h.scale

lemma chord (hv : v ∈ Icc (0:ℝ) 1) (hx : x ∈ inputs) (hy : y ∈ inputs)
    (hl : 0 ≤ l) (hu : 0 ≤ u) :
    R.loss p F c (blend v x y) (blend v l u) ≤
      blend v (R.loss p F c x l) (R.loss p F c y u)+0.26*spread v x y := by
  have hd := h.toSmooth.chord hv hx hy hl hu
  have h₁ := Spline.area_convex h.inc hv (p.A x+l) (p.A y+u)
  have h₂ := Spline.area_error h.lip (by norm_num) hv (p.A x) (p.A y)
  rw [show spread v (p.A x) (p.A y) = p.g^2*spread v x y by unfold spread Law.A; ring] at h₂
  have hs := spread_pos hv x y
  have hg := pow_le_pow_left₀ p.gpos h.g 2
  have hh : ∀ a b : ℝ, blend v (a/c) (b/c) = blend v a b/c :=
    fun _ _ => by unfold blend; ring
  unfold loss area
  rw [p.mix_A,← blend_add,hh,blend_sub,blend_sub,← sub_le_iff_le_add',← sub_div,
    div_le_iff₀ h.pos]
  unfold defect at h₁ h₂
  linarith only [h₁,h₂,hd,mul_le_mul_of_nonneg_right hg hs,
    mul_le_mul_of_nonneg_right h.scale hs,hs]

lemma monotone (hx : x ∈ inputs) (hl : 0 ≤ l) (hu : l ≤ u) :
    R.loss p F c x l ≤ R.loss p F c x u := by
  have hh := (h.toSmooth.credit_step hx hl hu).2
  have he : 0.18*((p.A x+u)-(p.A x+l)) ≤
      F.integral 1 (p.A x+u)-F.integral 1 (p.A x+l) := by
    have hi := change_bounds (g := F.val) (F.derive 0) F.continuous
      (x := p.A x+l) (y := p.A x+u) (a := 0.18) (b := F.val (p.A x+u)) (l := p.A x+l) (r := p.A x+u)
      (fun t ht => ⟨(h.fee _ hx).trans (h.inc.mono (by linarith [ht.1])),h.inc.mono ht.2⟩)
    exact (hi ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)).1
  rw [loss,loss,div_le_div_iff_of_pos_right h.pos,area,area]
  linarith

lemma interpolate (hv : v ∈ Icc (0:ℝ) 1) (hx : x ∈ inputs) (hy : y ∈ inputs)
    (a b : ℝ) :
    R.loss p F c (blend v x y) (p.lost (blend v x y) (blend v a b)) ≤
      blend v (R.loss p F c x (p.lost x a)) (R.loss p F c y (p.lost y b))+
        0.26*spread v x y :=
  (h.monotone (blend_mem hv hx hy) (le_max_left _ _) (p.mix_lost hv x y a b)).trans
    (h.chord hv hx hy (le_max_left _ _) (le_max_left _ _))

end Control
end Rebate
end
end Shannon.Row
