module

public import TorusNote.Local

@[expose] public section

/-!
## Keeping almost all the mass

The coarse approximation g detects the support. A finer approximation v
has nearly the same mean square. We remove points where the local
mean of |g-v| is large under either of the two displacement laws.
-/

noncomputable section
namespace TorusNote.Model
open Finset Filter
open scoped BigOperators Classical

variable {D : Model} {f g v : D.Signal} {e u t d p : ℝ}

def gap (g v : D.Signal) : D.Signal := fun i x => |g i x-v i x|

lemma gap_bound (hg : UnitRange g) (hv : UnitRange v) : BoundedBy (gap g v) 1 :=
  fun i x => (abs_abs _).trans_le (hg.diff hv i x)

lemma Approx.close (ag : Approx f g e) (av : Approx f v u) (hd : 0 < d) (h : e+u ≤ d^2) :
    ∀ᶠ i in (along : Filter ℕ), (𝔼 x, gap g v i x) ≤ d := by
  have hr := ag.reg.sub av.reg
  have hb := ag.values.diff av.values
  filter_upwards [ag.abs_test _ hr hb,av.test _ hr hb] with i hi hj
  have point (x : D.G i) :
      2*d*gap g v i x ≤ (f i x-v i x)*(g-v) i x - (f i x-g i x)*(g-v) i x + d^2 := by
    have he := sq_nonneg (|g i x-v i x|-d)
    simp only [gap,Pi.sub_apply]
    nlinarith [sq_abs (g i x-v i x)]
  have ht := expect_le_expect (s := univ) (fun x _ => point x)
  rw [← mul_expect, expect_add_distrib,expect_const univ_nonempty,expect_sub_distrib] at ht
  apply le_of_mul_le_mul_left _ hd
  linarith [(abs_le.mp hi).1]

def cutoff (g : D.Signal) (t : ℝ) : D.Signal := fun i x => clip (1 - (4*t)⁻¹*g i x)

lemma Approx.cut (ag : Approx f g e) (ht : 0 < t) :
    ∀ᶠ i in (along : Filter ℕ), (𝔼 x, f i x * cutoff g t i x) ≤ e+4*t := by
  have hr : Regular (cutoff g t) :=
    ((regular_const D (fun _ => 1)).sub (ag.reg.scale ((4*t)⁻¹))).post clip_contract
  have hv : UnitRange (cutoff g t) := fun _ _ => clip_mem _
  filter_upwards [ag.test _ hr hv.bound] with i hi
  have ub (x : D.G i) : g i x * cutoff g t i x ≤ 4*t := by
    by_cases h : g i x ≤ 4*t
    · exact (mul_le_of_le_one_right (ag.values i x).1 (hv i x).2).trans h
    have ha : 1 ≤ (4*t)⁻¹*g i x := (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)
    simp only [cutoff,clip,max_eq_right (sub_nonpos.mpr ha),min_eq_left zero_le_one,mul_zero]
    positivity
  simp only [sub_mul,expect_sub_distrib] at hi
  linarith [expect_le (s := univ) univ_nonempty (fun x _ => ub x)]

namespace Kernel

variable (W : Kernel D)

def Good (f g v : D.Signal) (t p : ℝ) (i : ℕ) (x : D.G i) : Prop :=
  0 < f i x ∧ 2*t < g i x ∧ W.first (gap g v) i x ≤ p ∧ W.last (gap g v) i x ≤ p

def kept (f g v : D.Signal) (t p : ℝ) (i : ℕ) : Finset (D.G i) :=
  univ.filter (W.Good f g v t p i)

lemma mem_kept {i : ℕ} {x : D.G i} :
    x ∈ W.kept f g v t p i ↔ W.Good f g v t p i x := by simp [kept]

lemma charge (vf : UnitRange f) (ht : 0 < t) (hp : 0 < p) (i : ℕ) (x : D.G i) :
    f i x ≤ (if x ∈ W.kept f g v t p i then (1:ℝ) else 0) +
      2*(f i x * cutoff g t i x) +
      (W.first (gap g v) i x + W.last (gap g v) i x)/p := by
  have h1 : 0 ≤ W.first (gap g v) i x :=
    expect_nonneg fun u _ => mul_nonneg (W.values i u).1 (abs_nonneg _)
  have h2 : 0 ≤ W.last (gap g v) i x := expect_nonneg fun u _ => expect_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (W.values i u).1 (W.values i v).1) (abs_nonneg _)
  have h3 := div_nonneg (add_nonneg h1 h2) hp.le
  have hf := vf i x
  have h4 : 0 ≤ f i x * cutoff g t i x := mul_nonneg hf.1 (clip_mem _).1
  split_ifs with hx
  · linarith [hf.2]
  by_cases h : 0 < f i x
  · by_cases hg : 2*t < g i x
    · have hm : p ≤ W.first (gap g v) i x + W.last (gap g v) i x := by
        by_contra! hn
        exact hx ((W.mem_kept).mpr ⟨h,hg,by linarith,by linarith⟩)
      linarith [hf.2,(one_le_div hp).mpr hm]
    have hle : (4*t)⁻¹*g i x ≤ 1/2 := (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
    have hc : 1/2 ≤ cutoff g t i x :=
      le_min (le_max_of_le_left (by linarith)) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hc h.le]
  linarith

theorem kept_mass (vf : UnitRange f) (ag : Approx f g e) (av : Approx f v u)
    (ht : 0 < t) (hp : 0 < p) (he : e ≤ t) (hu : e + u ≤ (p*t)^2) :
    ∀ᶠ i in (along : Filter ℕ), (𝔼 x, f i x) ≤
      ((W.kept f g v t p i).card:ℝ)/D.size i + 12*t := by
  filter_upwards [ag.cut ht,ag.close av (mul_pos hp ht) hu] with i hi hj
  apply (expect_le_expect (s := univ) (fun x _ => W.charge (g := g) (v := v) vf ht hp i x)).trans
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← expect_div,
    expect_add_distrib,W.mean_first,W.mean_last]
  have hk (s : Finset (D.G i)) :
      (𝔼 x, if x ∈ s then (1:ℝ) else 0) = (s.card:ℝ)/D.size i := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole,ZMod.card]
    simp
  rw [hk]
  have ha : ((𝔼 x, gap g v i x) + (𝔼 x, gap g v i x)) / p ≤ 2*t :=
    (div_le_iff₀ hp).mpr (by linarith)
  linarith

end Kernel
end TorusNote.Model
