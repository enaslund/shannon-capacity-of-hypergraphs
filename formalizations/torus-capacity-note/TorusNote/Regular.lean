module

public import TorusNote.Fourier
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-!
## Approximation on a sequence of finite cyclic groups

Fix a free ultrafilter. A family of functions is regular if, uniformly in
the group, its oscillation is small on a neighborhood given by finitely
many sequences of characters. No bound on the number of characters is
needed. We can therefore work with an energy increment without tracking
a regularity lemma's quantitative constants.
-/

noncomputable section
namespace TorusNote
open Finset Filter
open scoped BigOperators Classical

/-- All limiting arguments in the converse use the same ultrafilter. -/
def along : Ultrafilter ℕ := Ultrafilter.of atTop

lemma along_le : (along : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

structure Model where
  size : ℕ → ℕ
  positive : ∀ i, 0 < size i
  odd : ∀ i, Odd (size i)

namespace Model

instance (D : Model) (i : ℕ) : NeZero (D.size i) := ⟨(D.positive i).ne'⟩

abbrev G (D : Model) (i : ℕ) := ZMod (D.size i)
abbrev Signal (D : Model) := ∀ i, D.G i → ℝ
abbrev Freq (D : Model) := ∀ i, D.G i →+ UnitAddCircle
abbrev Point (D : Model) := ∀ i, D.G i

variable {D : Model} {f g : D.Signal}

def Near (s : Finset D.Freq) (r : ℝ) {i : ℕ} (x : D.G i) : Prop :=
  ∀ χ ∈ s, ‖χ i x‖ < r

lemma Near.mono {s t : Finset D.Freq} {r r' : ℝ} {i : ℕ} {x : D.G i}
    (h : Near s r x) (ht : t ⊆ s) (hr : r ≤ r') : Near t r' x :=
  fun χ hχ => lt_of_lt_of_le (h χ (ht hχ)) hr

def Regular (g : D.Signal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (s : Finset D.Freq) (r : ℝ), 0 < r ∧
    ∀ i (x y : D.G i), Near s r (x-y) → |g i x - g i y| < ε

lemma regular_const (D : Model) (c : ℕ → ℝ) :
    Regular (D := D) (fun i _ => c i) := by
  intro ε hε
  exact ⟨∅,1,one_pos,fun _ _ _ _ => by simpa using hε⟩

lemma Regular.shift (hf : Regular f) (a : D.Point) :
    Regular (D := D) (fun i x => f i (x - a i)) := by
  intro ε hε
  obtain ⟨s,r,hr,h⟩ := hf ε hε
  exact ⟨s,r,hr,fun i x y he => h i _ _ (by simpa using he)⟩

lemma Regular.pair (hf : Regular f) (hg : Regular g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset D.Freq) (r : ℝ), 0 < r ∧ ∀ i (x y : D.G i),
      Near s r (x-y) → |f i x - f i y| < ε ∧ |g i x - g i y| < ε := by
  obtain ⟨s,r,hr,h⟩ := hf ε hε
  obtain ⟨t,u,hu,k⟩ := hg ε hε
  exact ⟨s∪t,min r u,lt_min hr hu,fun i x y he =>
    ⟨h i x y (he.mono subset_union_left (min_le_left ..)),
      k i x y (he.mono subset_union_right (min_le_right ..))⟩⟩

lemma Regular.sub (hf : Regular f) (hg : Regular g) : Regular (f-g) := by
  intro ε hε
  obtain ⟨s,r,hr,h⟩ := hf.pair hg (half_pos hε)
  refine ⟨s,r,hr,fun i x y he => ?_⟩
  obtain ⟨hx,hy⟩ := h i x y he
  simp only [Pi.sub_apply,abs_lt] at hx hy ⊢
  constructor <;> linarith

lemma Regular.mul (hf : Regular f) (hg : Regular g) {M : ℝ} (hM : 0 < M)
    (bf : ∀ i x, |f i x| ≤ M) (bg : ∀ i x, |g i x| ≤ M) : Regular (f*g) := by
  intro ε hε
  obtain ⟨s,r,hr,h⟩ := hf.pair hg (by positivity : 0 < (ε/2)/M)
  refine ⟨s,r,hr,fun i x y he => ?_⟩
  obtain ⟨hx,hy⟩ := h i x y he
  have bound {a b : ℝ} (ha : |a| < ε/2/M) (hb : |b| ≤ M) : |a*b| < ε/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_lt ((lt_div_iff₀ hM).mp ha)
  simp only [Pi.mul_apply]
  rw [show f i x*g i x-f i y*g i y =
    (f i x-f i y)*g i x + (g i x-g i y)*f i y by ring]
  apply (abs_add_le _ _).trans_lt
  linarith [bound hx (bg i x),bound hy (bf i y)]

lemma Regular.scale (hf : Regular f) (a : ℝ) :
    Regular (D := D) (fun i x => a*f i x) := by
  intro ε hε
  obtain ⟨s,r,hr,h⟩ := hf (ε/(|a|+1)) (by positivity)
  refine ⟨s,r,hr,fun i x y he => ?_⟩
  rw [← mul_sub, abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).mp (h i x y he))

lemma Regular.post {u : ℝ → ℝ} (hf : Regular f)
    (hu : ∀ a b, |u a-u b| ≤ |a-b|) :
    Regular (D := D) (fun i x => u (f i x)) := by
  intro ε hε
  obtain ⟨s,r,hr,h⟩ := hf ε hε
  exact ⟨s,r,hr,fun i x y he => (hu _ _).trans_lt (h i x y he)⟩

lemma regular_phase (χ : D.Freq) {F : UnitAddCircle → ℝ} (hF : Continuous F) :
    Regular (D := D) (fun i x => F (χ i x)) := by
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) ε hε
  refine ⟨{χ}, r, hr, fun i x y he => ?_⟩
  rw [← Real.dist_eq]
  apply h
  rw [dist_eq_norm, ← map_sub]
  exact he χ (mem_singleton_self _)

def UnitRange (g : D.Signal) := ∀ i x, g i x ∈ Set.Icc (0:ℝ) 1

def BoundedBy (g : D.Signal) (M : ℝ) := ∀ i x, |g i x| ≤ M

lemma UnitRange.bound (hf : UnitRange f) : BoundedBy f 1 := by
  intro i x
  rw [abs_of_nonneg (hf i x).1]
  exact (hf i x).2

lemma UnitRange.diff (hf : UnitRange f) (hg : UnitRange g) : BoundedBy (f-g) 1 := by
  intro i x
  simp only [Pi.sub_apply, abs_le]
  constructor <;> linarith [(hf i x).1,(hf i x).2,(hg i x).1,(hg i x).2]

def clip (x : ℝ) := min (max x 0) 1

lemma clip_mem (x) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

lemma clip_fix {x} (h : x ∈ Set.Icc (0:ℝ) 1) : clip x = x := by
  rw [clip,max_eq_left h.1,min_eq_left h.2]

lemma clip_contract (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self (1:ℝ), abs_zero, max_eq_left (abs_nonneg _)]
  exact abs_max_sub_max_le_abs _ _ _

/-- The error has small correlation with every regular test. Each test
may have its own exceptional set outside the ultrafilter. -/
structure Approx (f g : D.Signal) (e : ℝ) : Prop where
  reg : Regular g
  values : UnitRange g
  test : ∀ h : D.Signal, Regular h → BoundedBy h 1 →
    ∀ᶠ i in (along : Filter ℕ), (𝔼 x, (f i x - g i x) * h i x) ≤ e

variable {e : ℝ}

lemma Approx.abs_test (a : Approx f g e) (h : D.Signal) (rh : Regular h)
    (bh : BoundedBy h 1) :
    ∀ᶠ i in (along : Filter ℕ), |𝔼 x, (f i x - g i x) * h i x| ≤ e := by
  have rn : Regular (-h) := by
    change Regular (D := D) (fun i x => -h i x)
    simpa using rh.scale (-1)
  have bn : BoundedBy (-h) 1 := fun i x => by simpa using bh i x
  filter_upwards [a.test h rh bh,a.test (-h) rn bn] with i hp hn
  simp only [Pi.neg_apply,mul_neg,expect_neg_distrib] at hn
  exact abs_le.mpr ⟨by linarith,hp⟩

private def err (f g : D.Signal) (i : ℕ) := 𝔼 x, (f i x-g i x)^2

private lemma improve (hf : UnitRange f) (he : 0 < e) (hg : Regular g) (vg : UnitRange g)
    (bad : ¬ Approx f g e) :
    ∃ v : D.Signal, Regular v ∧ UnitRange v ∧
      ∀ᶠ i in (along : Filter ℕ), err f v i ≤ err f g i - e^2 := by
  have hh : ∃ h : D.Signal, Regular h ∧ BoundedBy h 1 ∧
      ∀ᶠ i in (along : Filter ℕ), e < (𝔼 x, (f i x-g i x)*h i x) := by
    by_contra! hn
    apply bad
    refine ⟨hg,vg,fun h rh bh => ?_⟩
    exact hn h rh bh
  obtain ⟨h,rh,bh,ht⟩ := hh
  let v : D.Signal := fun i x => clip (g i x - (-e)*h i x)
  refine ⟨v,(hg.sub (rh.scale (-e))).post clip_contract,fun _ _ => clip_mem _,?_⟩
  filter_upwards [ht] with i hi
  have pt (x : D.G i) : (f i x - v i x)^2 ≤
      (f i x - g i x)^2 - 2*e*((f i x-g i x)*h i x) + e^2 := by
    have hh' := clip_contract (f i x) (g i x - (-e)*h i x)
    rw [clip_fix (hf i x)] at hh'
    apply (sq_le_sq.mpr hh').trans
    have hh'' := (sq_le_sq.mpr (show |h i x| ≤ |(1:ℝ)| by simpa using bh i x))
    nlinarith [mul_le_mul_of_nonneg_left hh'' (sq_nonneg e)]
  apply (expect_le_expect (fun x _ => pt x)).trans
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const univ_nonempty]
  unfold err
  nlinarith [mul_lt_mul_of_pos_left hi he]

/-- The clipped energy can decrease by e² only finitely often. -/
theorem approximate (hf : UnitRange f) (he : 0 < e) : ∃ g, Approx f g e := by
  by_contra! bad
  have step (n : ℕ) : ∃ g : D.Signal, Regular g ∧ UnitRange g ∧
      ∀ᶠ i in (along : Filter ℕ), err f g i ≤ 1 - n*e^2 := by
    induction n with
    | zero =>
      refine ⟨fun _ _ => 0,regular_const D _,fun _ _ => ⟨le_rfl,zero_le_one⟩,?_⟩
      filter_upwards with i
      simp only [Nat.cast_zero,zero_mul,sub_zero,err]
      exact expect_le univ_nonempty (fun x _ => by
        simpa using pow_le_pow_left₀ (hf i x).1 (hf i x).2 2)
    | succ n ih =>
      obtain ⟨g,rg,vg,hg⟩ := ih
      obtain ⟨v,rv,vv,hv⟩ := improve hf he rg vg (bad g)
      refine ⟨v,rv,vv,?_⟩
      filter_upwards [hg,hv] with i hi hj
      rw [Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e^2)
  obtain ⟨g,_,_,hg⟩ := step n
  obtain ⟨i,hi⟩ := hg.exists
  have h0 : 0 ≤ err f g i := expect_nonneg fun _ _ => sq_nonneg _
  linarith [(div_lt_iff₀ (by positivity : 0 < e^2)).mp hn]

end Model
end TorusNote
