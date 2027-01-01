module

public import TorusNote.Regular

@[expose] public section

/-!
## Uniform Fourier control from regular test functions

A bad frequency and a bad translate could be chosen separately in each
cyclic group. Together they would give one regular test family.
-/

noncomputable section
namespace TorusNote.Model
open Finset Filter ZMod
open scoped BigOperators Classical

variable {D : Model} {f g : D.Signal} {e M : ℝ}

lemma uniform_eventually {α : ℕ → Type} [∀ i, Nonempty (α i)]
    {p : ∀ i, α i → Prop} (h : ∀ a : ∀ i, α i, ∀ᶠ i in (along : Filter ℕ), p i (a i)) :
    ∀ᶠ i in (along : Filter ℕ), ∀ a, p i a := by
  have pick (i : ℕ) : ∃ x, p i x → ∀ a, p i a := by
    by_cases hi : ∀ a, p i a
    · exact ⟨Classical.arbitrary _, fun _ => hi⟩
    obtain ⟨x,hx⟩ := not_forall.mp hi
    exact ⟨x,fun h => (hx h).elim⟩
  choose a ha using pick
  exact (h a).mono ha

lemma Approx.scaled_test (a : Approx f g e) (hM : 0 < M) (h : D.Signal)
    (rh : Regular h) (bh : BoundedBy h M) :
    ∀ᶠ i in (along : Filter ℕ), |𝔼 x, (f i x-g i x)*h i x| ≤ M*e := by
  have bd : BoundedBy (D := D) (fun i x => M⁻¹ * h i x) 1 := by
    intro i x
    rw [abs_mul,abs_of_pos (inv_pos.mpr hM),inv_mul_le_iff₀ hM,mul_one]
    exact bh i x
  filter_upwards [a.abs_test _ (rh.scale M⁻¹) bd] with i hi
  simp only [mul_left_comm (_ - _) M⁻¹, ← mul_expect,abs_mul, abs_of_pos (inv_pos.mpr hM),
    inv_mul_le_iff₀ hM] at hi
  exact hi

lemma Approx.weighted_low (a : Approx f g e) (hM : 1 ≤ M)
    (K : D.Signal) (reg : Regular K) (b : BoundedBy K M) :
    ∀ᶠ i in (along : Filter ℕ), Low (fun x => (f i x-g i x)*K i x) (2*M*e) := by
  have hM' := zero_lt_one.trans_le hM
  apply uniform_eventually (α := D.G)
  intro r
  let χ : D.Freq := fun i => toAddCircle.comp (AddMonoidHom.mulRight (r i))
  let z (i : ℕ) (x : D.G i) := stdAddChar (x*r i)
  have nz (i) (x : D.G i) : ‖z i x‖ = 1 := Circle.norm_coe _
  have hr : Regular (D := D) (fun i x => (z i x).re) :=
    regular_phase χ (F := fun t => (AddCircle.toCircle t : ℂ).re)
      (Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle))
  have hi : Regular (D := D) (fun i x => (z i x).im) :=
    regular_phase χ (F := fun t => (AddCircle.toCircle t : ℂ).im)
      (Complex.continuous_im.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle))
  have test (u : D.Signal) (hu : Regular u) (bu : BoundedBy u 1) :
      ∀ᶠ i in (along : Filter ℕ), |𝔼 x, (f i x-g i x)*(K i x*u i x)| ≤ M*e := by
    refine a.scaled_test hM' (K*u) (reg.mul hu hM' b (fun i x => (bu i x).trans hM)) ?_
    intro i x
    rw [Pi.mul_apply, Pi.mul_apply, abs_mul]
    exact (mul_le_mul (b i x) (bu i x) (abs_nonneg _) hM'.le).trans_eq (mul_one M)
  filter_upwards [test _ hr (fun i x => (Complex.abs_re_le_norm _).trans_eq (nz i x)),
    test _ hi (fun i x => (Complex.abs_im_le_norm _).trans_eq (nz i x))] with i h₁ h₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [coeff, Complex.re_expect, Complex.im_expect, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul,add_zero,sub_zero,mul_assoc]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma Approx.uniform_low (a : Approx f g e) (hM : 1 ≤ M)
    (K : D.Signal) (reg : Regular K) (b : BoundedBy K M) :
    ∀ᶠ i in (along : Filter ℕ), ∀ y, Low
      (fun x => f i x * K i (x-y) - g i x * K i (x-y)) (2*M*e) := by
  apply uniform_eventually (α := D.G)
  intro y
  simp only [← sub_mul]
  exact a.weighted_low hM _ (reg.shift y) (fun i x => b i _)

lemma Approx.low (a : Approx f g e) (hM : 1 ≤ M) :
    ∀ᶠ i in (along : Filter ℕ), Low (f i - g i) (2*M*e) := by
  have b : BoundedBy (D := D) (fun _ _ => 1) M := fun _ _ => by simpa using hM
  filter_upwards [a.weighted_low hM _ (regular_const D _) b] with i hi
  change Low (fun x => f i x - g i x) _
  simpa only [mul_one] using hi

end TorusNote.Model
