module

public import F5Lines.Capacity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# The six-coordinate lift

Add a linear coordinate, an anisotropic quadratic and an anisotropic
cubic. On a line, successive leading coefficients detect the direction.
The other five coordinates parametrize each fiber freely.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Lift
open Box Finset

def q (a b : F) := a^2 - 2*b^2

def c (a b e : F) := a*(a-e)^2 + a*b^2 + 3*a*b*e - b^3 - b*e^2 + e^3

private theorem qan : ∀ a b, q a b = 0 → a = 0 ∧ b = 0 := by
  unfold q
  decide +kernel

private theorem can : ∀ a b e, c a b e = 0 → a = 0 ∧ b = 0 ∧ e = 0 := by
  unfold c
  decide +kernel

private def poly (a b e d : F) (t : Fin 5) : F :=
  a + b*t.val + e*t.val^2 + d*t.val^3

set_option maxHeartbeats 800000 in
private theorem poly_test : ∀ a b e d, Z (poly a b e d) ∧ (Flat (poly a b e d) →
    b = 0 ∧ e = 0 ∧ d = 0) := by
  have aux : ∀ a b e d : F, (a + (a+b+e+d) + (a+2*b+4*e+8*d) +
      (a+3*b+9*e+27*d) + (a+4*b+16*e+64*d) = 0) ∧
      (a+b+e+d = a → a+2*b+4*e+8*d = a → a+3*b+9*e+27*d = a →
        b = 0 ∧ e = 0 ∧ d = 0) := by decide +kernel
  intro a b e d
  obtain ⟨hz, h⟩ := aux a b e d
  constructor
  · rw [Z, Fin.sum_univ_five]
    convert hz using 1
    norm_num [poly]
    ring
  · intro hf
    have f := hf 1 0
    have g := hf 2 0
    have i := hf 3 0
    norm_num [poly] at f g i
    exact h f (by linear_combination g) (by linear_combination i)

private theorem expand (a b e u v w : F) :
    ∃ l k : F, ∀ t : F, c (a+t*u) (b+t*v) (e+t*w) =
      c a b e + l*t + k*t^2 + c u v w*t^3 := by
  refine ⟨u*(a-e)^2 + 2*a*(a-e)*(u-w) + u*b^2 + 2*a*b*v +
    3*(u*b*e+a*v*e+a*b*w) - 3*b^2*v - v*e^2 - 2*b*e*w + 3*e^2*w,
    a*(u-w)^2 + 2*u*(a-e)*(u-w) + a*v^2 + 2*u*b*v +
    3*(a*v*w+u*b*w+u*v*e) - 3*b*v^2 - b*w^2 - 2*v*e*w + 3*e*w^2, ?_⟩
  intro t
  unfold c
  ring

def label (x : Fin 6 → F) := x 0 + q (x 1) (x 2) + c (x 3) (x 4) (x 5)

private theorem test (y : Fin 5 → Fin 6 → F) (h : ∀ i, P55 (fun t => y t i)) :
    Z (fun t => label (y t)) ∧ (Flat (fun t => label (y t)) → Flat y) := by
  unfold P55 at h
  choose x d hd using h
  obtain ⟨l, k, hc⟩ := expand (x 3) (x 4) (x 5) (d 3) (d 4) (d 5)
  let b := d 0 + 2*x 1*d 1 - 4*x 2*d 2
  have hp : (fun t => label (y t)) = poly (label x) (b+l)
      (q (d 1) (d 2)+k) (c (d 3) (d 4) (d 5)) := by
    funext t
    simp only [poly, label, hd, hc, b, q]
    ring
  rw [hp]
  obtain ⟨hz, hf⟩ := poly_test (label x) (b+l) (q (d 1) (d 2)+k) (c (d 3) (d 4) (d 5))
  refine ⟨hz, fun hy => ?_⟩
  obtain ⟨h₃, h₄, h₅⟩ := can _ _ _ (hf hy).2.2
  have eq : (fun t => label (y t)) = poly (label x) b (q (d 1) (d 2)) 0 := by
    funext t
    simp only [poly, label, hd, h₃, h₄, h₅, b, q]
    ring_nf
  rw [← hp, eq] at hy
  obtain ⟨hb, hq, _⟩ := (poly_test ..).2 hy
  obtain ⟨h₁, h₂⟩ := qan _ _ hq
  have h₀ : d 0 = 0 := by simpa [b, h₁, h₂] using hb
  have hd' (i) : d i = 0 := by fin_cases i <;> assumption
  intro t u
  funext i
  simp [hd, hd']

def fiber (a : F) (x : Fin 5 → F) : Fin 6 → F :=
  Fin.cons (a - q (x 0) (x 1) - c (x 2) (x 3) (x 4)) x

theorem value (a x) : label (fiber a x) = a := by
  change a - q (x 0) (x 1) - c (x 2) (x 3) (x 4) + q (x 0) (x 1) + c (x 2) (x 3) (x 4) = a
  ring

theorem lower : 5^5 * capacity Z ≤ capacity P55 ^ 6 := by
  obtain ⟨V, hV⟩ := attain pdiag
  let Q := point (5^5) (by norm_num) ⊗₅ zeroSum
  let B : Box := ⟨Fin 5 → F, Flat, fun _ _ _ => rfl, fun _ => 1, fun _ => zero_le_one⟩
  let f (a : Q.A) : Map B (lines.power 6) :=
    ⟨fiber a.2, fun x hx => by
      have hs := (test _ hx).2 (fun i j => (value a.2 (x i)).trans (value a.2 (x j)).symm)
      intro t u
      funext j
      exact congrFun (hs t u) j.succ, fun _ => by simp [B, lines, power, Box.pi, plain]⟩
  have D : Cover (lines.power 6) Q (fun _ => B) := by
    refine ⟨f, fun i x h => ⟨trivial, ?_⟩⟩
    have hz := (test (fun t => fiber (i t).2 (x t)) h).1
    have e : (fun t => label (fiber (i t).2 (x t))) = fun t => (i t).2 := funext fun _ => value _ _
    rw [e] at hz
    exact hz
  have hb : 5^5 ≤ V.v B := by
    have h : B.Indep (fun x : Fin 5 → F => x) := fun _ h => h
    norm_num
    simpa [B, Fintype.card_fun, ZMod.card, F] using V.code h
  have hq := V.quotient D fun _ => by change 5^5 * (1:ℝ) ≤ _; rwa [mul_one]
  unfold Q at hq
  rw [V.prod, V.point_eq, V.pow_eq, hV] at hq
  exact (mul_le_mul_of_nonneg_left (V.capacity_le zdiag) (by norm_num : (0:ℝ) ≤ 5^5)).trans hq

end Shannon.Lines.Lift
