module

public import Corners.Trial.Classes

/-! # Finite trials for a translated mesh in the plane -/

@[expose] public section
noncomputable section
namespace Corners.Trial
open MeasureTheory Set Real Coding

def axes {G : Type} [AddCommGroup G] (z : G × G) : Axis → G :=
  ![z.1,z.2,-(z.1+z.2)]

def sampleAt (m : ℕ) (a : ℝ × ℝ) (z : ℤ × ℤ) :=
  (point m a.1 z.1,point m a.2 z.2)

lemma axis_sample (m) (a : ℝ × ℝ) (z : ℤ × ℤ) (l : Axis) :
    axes (sampleAt m a z) l = point m (axes a l) (axes z l) := by
  fin_cases l <;> simp [axes,sampleAt,point]
  ring

def density (f : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  mix (f z.1 * r z.1 z.2) (f z.2 * r z.2 (-(z.1+z.2)))
    (f (-(z.1+z.2)) * r (-(z.1+z.2)) z.1)

variable {p m : ℕ} {f : ℝ → ℝ} {r : ℝ → ℝ → ℝ}

lemma Rule.nonneg {P : ℝ} (hr : Rule P f r) (hf : Bell f) (z) :
    0 ≤ density f r z := mix_nonneg (mul_nonneg (hf.pos _).le (hr.nn _ _))
      (mul_nonneg (hf.pos _).le (hr.nn _ _)) (mul_nonneg (hf.pos _).le (hr.nn _ _))

lemma density_cube {P : ℝ} (hf : Bell f) (hr : Rule P f r) (z) :
    density f r z ^ 3 = (∏ l : Axis, f (axes z l) * r (axes z l) (axes z (l+1))) ^ 2 := by
  have hn (t u) := mul_nonneg (hf.pos t).le (hr.nn t u)
  rw [density,mix,← rpow_mul_natCast (mul_nonneg (mul_nonneg (hn _ _) (hn _ _)) (hn _ _)),
    show (2/3:ℝ)*(↑(3:ℕ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,Fin.prod_univ_three]
  rfl

theorem finite_trial [NeZero m] (hp : 0 < p) (hpm : p.Coprime m) (hf : Bell f) (hr : Rule p f r)
    (a : ℝ × ℝ) (S : Finset (ℤ × ℤ)) :
    ∃ t : Coding.Trial p m, t.value =
      (∑ z ∈ S, density f r (sampleAt m a z)) / ((m:ℝ)/p + 2*f 0)^2 := by
  let T (l : Axis) (i : S) := axes i.val l
  have ht : Balanced T := fun i => add_neg_cancel _
  have hi : Function.Injective (triple T) := fun i j h =>
    Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  let H := (m:ℝ)/p + 2*f 0
  let g := fun i : S => density f r (sampleAt m a i.val) / H^2
  choose w v hw hv he using factor (m := m) hp hpm hf hr T (axes a)
  have hg (i : S) : g i ^ 3 = (∏ l, w l i * v l i)^2 := by
    unfold g
    rw [div_pow,density_cube hf hr]
    simp_rw [he,axis_sample,T, Finset.prod_div_distrib]
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow]
    unfold H
    ring
  let t : Coding.Trial p m := {
    A := S, T := T, sum := ht, inj := hi, w := w, v := v, first := hw,
    second := hv, g := g, cube := hg }
  refine ⟨t,?_⟩
  change (∑ i : S, density f r (sampleAt m a i.val) / H^2) = _
  rw [← Finset.sum_div]
  exact congrArg (· / H^2) (Finset.sum_attach S (fun z => density f r (sampleAt m a z)))

end Corners.Trial
