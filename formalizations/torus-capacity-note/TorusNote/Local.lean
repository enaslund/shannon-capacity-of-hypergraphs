module

public import TorusNote.Kernel
public import TorusNote.Tests

@[expose] public section

/-!
## Localized progression counts

The first two entries have independent displacements u and v with law K.
The last one then has displacement 2v-u. Both laws preserve the mean
of a function, and averaging against the last law gives a regular function.
-/

noncomputable section
namespace TorusNote.Model.Kernel
open Finset Filter
open scoped BigOperators

variable {D : Model} (W : Kernel D) {i : ℕ}

def pair (i : ℕ) (F : D.G i → D.G i → ℝ) : ℝ :=
  𝔼 u, 𝔼 v, W.K i u * W.K i v * F u v

def first (h : D.Signal) : D.Signal := fun i x => 𝔼 u, W.K i u * h i (x+u)

def last (h : D.Signal) : D.Signal := fun i z => W.pair i (fun u v => h i (z+2*v-u))

def count (h : D.Signal) (i : ℕ) (x y : D.G i) :=
  W.pair i (fun u v => h i (x+u) * h i (y+v) * h i ((2*y-x)+2*v-u))

lemma pair_const (i : ℕ) (c : ℝ) : W.pair i (fun _ _ => c) = c := by
  simp only [pair,← expect_mul,← mul_expect,W.mean,mul_one,one_mul]

lemma pair_mono {F H : D.G i → D.G i → ℝ}
    (le : ∀ u v, 0 < W.K i u → 0 < W.K i v → F u v ≤ H u v) :
    W.pair i F ≤ W.pair i H := by
  refine expect_le_expect (fun u _ => expect_le_expect (fun v _ => ?_))
  rcases (W.values i u).1.eq_or_lt with h|h
  · simp [← h]
  rcases (W.values i v).1.eq_or_lt with k|k
  · simp [← k]
  exact mul_le_mul_of_nonneg_left (le _ _ h k) (mul_pos h k).le

lemma pair_add (F H : D.G i → D.G i → ℝ) :
    W.pair i (fun u v => F u v + H u v) = W.pair i F + W.pair i H := by
  simp only [pair,mul_add,expect_add_distrib]

lemma pair_sub (F H : D.G i → D.G i → ℝ) :
    W.pair i (fun u v => F u v - H u v) = W.pair i F - W.pair i H := by
  simp only [pair,mul_sub,expect_sub_distrib]

lemma pair_first (h : D.Signal) (x : D.G i) :
    W.pair i (fun u _ => h i (x+u)) = W.first h i x := by
  simp only [pair,first,← expect_mul,← mul_expect,W.mean,mul_one]

lemma pair_second (h : D.Signal) (y : D.G i) :
    W.pair i (fun _ v => h i (y+v)) = W.first h i y := by
  unfold pair
  rw [expect_comm]
  simp only [first,← expect_mul,W.mean,one_mul]

lemma mean_first (h : D.Signal) (i : ℕ) : (𝔼 x, W.first h i x) = 𝔼 x, h i x := by
  unfold first
  rw [expect_comm]
  have tr (u : D.G i) : (𝔼 x, h i (x+u)) = 𝔼 x, h i x :=
    Fintype.expect_equiv (Equiv.addRight u) _ _ fun _ => rfl
  simp only [← mul_expect,tr,← expect_mul,W.mean,one_mul]

lemma mean_last (h : D.Signal) (i : ℕ) : (𝔼 x, W.last h i x) = 𝔼 x, h i x := by
  unfold last pair
  rw [expect_comm]
  have tr (u v : D.G i) : (𝔼 x, h i (x+2*v-u)) = 𝔼 x, h i x :=
    Fintype.expect_equiv ((Equiv.addRight (2*v)).trans (Equiv.subRight u)) _ _ fun _ => rfl
  apply Eq.trans _ (W.pair_const i (𝔼 x, h i x))
  refine expect_congr rfl (fun u _ => ?_)
  rw [expect_comm]
  simp only [← mul_expect,tr]

lemma last_eq (h : D.Signal) (z : D.G i) :
    W.last h i z = 𝔼 u, 𝔼 v, W.K i (z+u)*W.K i v*h i (2*v-u) := by
  symm
  refine Fintype.expect_equiv (Equiv.addLeft z) _ _ ?_
  intro u
  simp [show ∀ v : D.G i, z+2*v-(z+u) = 2*v-u by intro; abel]

lemma last_regular {h : D.Signal} (bh : BoundedBy h 1) : Regular (W.last h) := by
  intro ε hε
  obtain ⟨s,r,hr,hh⟩ := W.reg (ε/2) (half_pos hε)
  refine ⟨s,r,hr,fun i x y he => ?_⟩
  rw [W.last_eq, W.last_eq,← expect_sub_distrib]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (abs_expect_le _ _).trans
  refine expect_le univ_nonempty (fun u _ => ?_)
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  have hbound : (𝔼 v, ε/2 * W.K i v) = ε/2 := by rw [← mul_expect, W.mean, mul_one]
  apply le_trans _ hbound.le
  apply expect_le_expect
  intro v _
  have hk := (W.values i v).1
  have hl := hh i (x+u) (y+u) (by simpa using he)
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hk]
  exact (mul_le_of_le_one_right (by positivity) (bh _ _)).trans
    (mul_le_mul_of_nonneg_right hl.le hk)

lemma count_eq (h : D.Signal) (x y : D.G i) :
    W.count h i x y =
      triples (fun a => h i a * W.K i (a-x)) (fun b => h i b * W.K i (b-y)) (h i) := by
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun u =>
    Fintype.expect_equiv (Equiv.addLeft y) _ _ fun v => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left,
    show (2*y-x)+2*v-u = 2*(y+v)-(x+u) by ring]
  ring

lemma count_change {f g : D.Signal} {e : ℝ} (hf : UnitRange f)
    (a : Approx f g e) (he : 0 < e) :
    ∀ᶠ i in (along : Filter ℕ), ∀ x y, |W.count f i x y - W.count g i x y| ≤ 18*W.M^3*e := by
  filter_upwards [a.uniform_low W.one_le _ W.reg W.bound, a.low W.one_le] with i hi hl
  intro x y
  rw [W.count_eq, W.count_eq]
  have bound {h : D.Signal} (v : UnitRange h) (z u : D.G i) :
      h i u * W.K i (u-z) ∈ Set.Icc 0 W.M :=
    ⟨mul_nonneg (v i u).1 (W.values i _).1,(mul_le_mul_of_nonneg_right (v i u).2
      (W.values i _).1).trans ((one_mul _).trans_le (W.values i _).2)⟩
  have hM := zero_lt_one.trans_le W.one_le
  apply (triples_change (D.odd i) (bound hf x) (bound hf y)
    (fun u => ⟨(hf i u).1,(hf i u).2.trans W.one_le⟩) (bound a.values x) (bound a.values y)
    (fun u => ⟨(a.values i u).1,(a.values i u).2.trans W.one_le⟩) (by positivity) (hi x) (hi y)
    hl).trans_eq
  ring

lemma witness {f : D.Signal} (vf : UnitRange f) {x y : D.G i} (h : 0 < W.count f i x y) :
    ∃ u v, 0 < W.K i u ∧ 0 < W.K i v ∧
      0 < f i (x+u) ∧ 0 < f i (y+v) ∧ 0 < f i ((2*y-x)+2*v-u) := by
  by_contra! hn
  apply h.not_ge
  apply le_trans _ (W.pair_const i 0).le
  apply W.pair_mono
  intro u v hu hv
  rcases (vf i (x+u)).1.eq_or_lt with h₁|h₁
  · simp [← h₁]
  rcases (vf i (y+v)).1.eq_or_lt with h₂|h₂
  · simp [← h₂]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos h₁ h₂).le (hn u v hu hv h₁ h₂)

end TorusNote.Model.Kernel
