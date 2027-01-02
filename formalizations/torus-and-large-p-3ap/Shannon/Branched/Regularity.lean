module

public import Shannon.Branched.Model

@[expose] public section

/-!
# The shape of the payments

Each payment is the difference of two convex functions. Bounding the
supporting slopes of the first controls the loss upon interpolation.
The maximum in an endpoint payment needs no special treatment at a switch.
-/

namespace Shannon.Probe.Bin
noncomputable section
open Set MeasureTheory intervalIntegral

def Supports (k : ℝ) (f : ℝ → ℝ) :=
  ∀ x : ℝ, ∃ s ∈ Icc (0:ℝ) k, ∀ y : ℝ, f x + (y-x)*s ≤ f y

def Regular (k : ℝ) (f : ℝ → ℝ) :=
  ∃ g h : ℝ → ℝ, Supports k g ∧ Supports k h ∧ ∀ x, f x = g x - h x

namespace Supports
variable {k l : ℝ} {f g : ℝ → ℝ}

lemma add (hf : Supports k f) (hg : Supports l g) : Supports (k+l) (fun x => f x + g x) := by
  intro x
  obtain ⟨s,⟨a,b⟩,hs⟩ := hf x
  obtain ⟨t,⟨c,d⟩,ht⟩ := hg x
  exact ⟨s+t,⟨add_nonneg a c,add_le_add b d⟩,fun y => by linarith [hs y,ht y]⟩

lemma shift (hf : Supports k f) (c : ℝ) : Supports k (fun x => f x+c) := by
  intro x
  obtain ⟨s,a,h⟩ := hf x
  exact ⟨s,a,fun y => by linarith [h y]⟩

lemma sup (hf : Supports k f) (hg : Supports k g) : Supports k (fun x => max (f x) (g x)) := by
  intro x
  dsimp only
  rcases le_total (f x) (g x) with h|h
  · obtain ⟨s,a,b⟩ := hg x
    rw [max_eq_right h]
    exact ⟨s,a,fun y => (b y).trans (le_max_right _ _)⟩
  obtain ⟨s,a,b⟩ := hf x
  rw [max_eq_left h]
  exact ⟨s,a,fun y => (b y).trans (le_max_left _ _)⟩

lemma scale (hf : Supports k f) {s : ℝ} (hs : 0 < s) :
    Supports (k/s) (fun x => f x / s) := by
  intro x
  obtain ⟨t,⟨a,b⟩,h⟩ := hf x
  refine ⟨t/s,⟨div_nonneg a hs.le,div_le_div_of_nonneg_right b hs.le⟩,fun y => ?_⟩
  rw [← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hs]
  exact h y

lemma average (hf : Supports k f) (hg : Supports k g) :
    Supports k (fun x => (f x+g x)/2) := by
  simpa only [show (k+k)/2=k by ring] using (hf.add hg).scale (by norm_num : (0:ℝ)<2)

lemma discount (hf : Supports k f) {s : ℝ} (hs : 1 ≤ s) :
    Supports k (fun x => f x / s) := by
  intro x
  obtain ⟨t,⟨a,b⟩,h⟩ := hf.scale (zero_lt_one.trans_le hs) x
  have hk : 0 ≤ k := by
    obtain ⟨t,h,_⟩ := hf x
    exact h.1.trans h.2
  exact ⟨t,⟨a,b.trans (div_le_self hk hs)⟩,h⟩

lemma line {F : ℝ → ℝ} (h : Monotone F) (x y : ℝ) :
    area F x + (y-x)*F x ≤ area F y := by
  unfold area
  rw [← integral_add_adjacent_intervals (h.intervalIntegrable (b := x)) (h.intervalIntegrable (b := y))]
  apply add_le_add le_rfl
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  rcases le_total x y with hl|hl
  · exact integral_mono_on_of_le_Ioo hl intervalIntegrable_const h.intervalIntegrable
      (fun t ht => h ht.1.le)
  conv_lhs => rw [integral_symm]
  conv_rhs => rw [integral_symm]
  rw [neg_le_neg_iff]
  exact integral_mono_on_of_le_Ioo hl h.intervalIntegrable intervalIntegrable_const
    (fun t ht => h ht.2.le)

end Supports

namespace Row
variable {r : Row} {F : ℝ → ℝ}

def A (r : Row) (m : Bool) (F : ℝ → ℝ) (v x : ℝ) :=
  r.scale * area F ((r.point m x-v)/r.scale)

lemma window (hr : r.sound) (hF : Monotone F) (m x l u) :
    (∫ t in l..u, r.call m F x t) = r.A m F l x - r.A m F u x := by
  have he := (params hr).2.2.2.2
  unfold call
  rw [integral_comp_sub_left (fun t => F (t/r.scale)),integral_comp_div F he.ne',smul_eq_mul]
  unfold A area
  rw [← mul_sub,← integral_interval_sub_left hF.intervalIntegrable hF.intervalIntegrable]

lemma supported (hr : r.sound) (hF : Bounded F) (m v) :
    Supports r.speed (r.A m F v) := by
  intro x
  have hb := (params hr).2.2.2.1
  have ha := (params hr).2.2.2.2
  let t (z) := (r.point m z - v)/r.scale
  refine ⟨r.speed*F (t x),⟨mul_nonneg hb.le (hF.2 _).1,
    mul_le_of_le_one_right hb.le (hF.2 _).2⟩,fun y => ?_⟩
  have h := mul_le_mul_of_nonneg_left (Supports.line hF.1 (t x) (t y)) ha.le
  have he : r.scale*(t y-t x) = (y-x)*r.speed := by
    unfold t point
    field_simp; ring
  rw [mul_add,← mul_assoc,he,mul_assoc] at h
  exact h

variable [regime : Policy] (V : Prices)

lemma regular (hr : r.sound) (hF : Bounded F) (m : Bool) :
    Regular (2*r.speed) (r.nextReal V m F) := by
  rw [two_mul]
  have hc := supported hr hF
  have hp := (rate_bounds V hr).1
  cases m
  · let v := r.center*(saved V-3/5)
    let y := 2-3/5*r.center
    refine ⟨_,_,((hc false 0).add ((hc false 2).sup
      ((hc false y).shift v))).discount hp,
      ((hc false 1).add (hc false 2)).discount hp,fun x => ?_⟩
    simp only [nextReal,income,Bool.false_eq_true,ite_false,area,extra,window hr hF.1,← sub_div,
      v,y,center]
    congr 1
    rcases le_total (r.A false F 2 x)
      (r.A false F (2-3/5*((r.L+r.H)/2)) x + (r.L+r.H)/2*(saved V-3/5)) with h|h
    · rw [max_eq_right h,max_eq_right (by linarith)]
      ring
    rw [max_eq_left h,max_eq_left (by linarith)]
    ring
  refine ⟨_,_,((hc true 0).add (hc true 0)).discount hp,
    (((hc true r.L).add (hc true (1-r.L))).average
      ((hc true r.H).add (hc true (1-r.H)))).discount hp,fun x => ?_⟩
  simp only [nextReal,income,ite_true,twice,area,window hr hF.1]
  ring

end Row

def speed : List Row → ℝ
  | [] => 0
  | r::_ => 2*r.speed

lemma model_regular [regime : Policy] (V : Prices) {rs : List Row}
    (h : ∀ r ∈ rs, r.sound) (m : Bool) : Regular (speed rs) (model V m rs) := by
  cases rs with
  | nil =>
    have hc : Supports 0 (fun _ => 0) := fun _ => ⟨0,⟨le_rfl,le_rfl⟩,by simp⟩
    exact ⟨_,_,hc,hc,by simp [model]⟩
  | cons r rs =>
    have hl := fun x hx => h x (List.mem_cons_of_mem r hx)
    exact Row.regular V (h r (by simp)) ((model_bounded V hl m).clip_bound m) m

end
end Shannon.Probe.Bin
