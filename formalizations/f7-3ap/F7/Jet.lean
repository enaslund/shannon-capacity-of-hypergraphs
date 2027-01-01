module

public import F7.Digits

/-!
# Exact evaluation of a polynomial and its first variation

A jet stores a common denominator scale^d, a value numerator w, and
the vector of logarithmic derivatives coded as a natural number.
Addition clears denominators. Multiplication uses the product rule.
-/

@[expose] public section
namespace Shannon.Seven
open Real

lemma scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

noncomputable def direction (p : ℕ → ℕ) (v : ℕ → ℝ) (i : ℕ) :=
  log (v i * scale / (p i : ℝ))

structure Jet where
  d : ℕ
  w : ℕ
  g : ℕ
  deriving Inhabited, DecidableEq

namespace Jet

def add (u v : Jet) : Jet :=
  let n := max u.d v.d
  let a := scale ^ (n - u.d)
  let b := scale ^ (n - v.d)
  ⟨n, a * u.w + b * v.w, a * u.g + b * v.g⟩

def mul (u v : Jet) : Jet :=
  ⟨u.d + v.d, u.w * v.w, v.w * u.g + u.w * v.g⟩

def point (B : ℕ) (p : ℕ → ℕ) (i : ℕ) : Jet :=
  ⟨1, p i, if i < 21 then B^i * p i else 0⟩

def Fits (B : ℕ) (L : ℕ → ℝ) (x : ℝ) (u : Jet) : Prop :=
  ∃ f : ℕ → ℕ, u.g = Coeff.pack B f ∧ (∀ i, f i ≤ u.d * u.w) ∧
    Tangent u.w (dot f L) (x * (scale : ℝ) ^ u.d)

variable {B : ℕ} {L : ℕ → ℝ} {u v : Jet} {x y : ℝ}

lemma Fits.const {n a : ℕ} (h : x * scale ^ n = (a : ℝ)) :
    Fits B L x ⟨n,a,0⟩ := by
  refine ⟨fun _ => 0, by simp [Coeff.pack], fun _ => Nat.zero_le _, ?_⟩
  simpa [dot, h] using Tangent.const (a := (a : ℝ)) (by positivity)

lemma Fits.point {p : ℕ → ℕ} {v : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hv : ∀ i, 0 < v i)
    (hL : ∀ i ≥ 21, direction p v i = 0) (i : ℕ) :
    Fits B (direction p v) (v i) (Jet.point B p i) := by
  refine ⟨spike i (p i), (Coeff.singleton B i (p i)).symm, ?_, ?_⟩
  · intro j
    simp [Jet.point, spike]
    split <;> omega
  · rw [dot_spike _ _ _ hL, Jet.point]
    simp only [pow_one]
    exact Tangent.term (by exact_mod_cast hp i) (mul_pos (hv i) scale_pos)

private lemma adjust (n : ℕ) (h : u.d ≤ n) {t : ℝ}
    (ht : Tangent u.w t (x * (scale : ℝ) ^ u.d)) :
    Tangent (↑(scale ^ (n-u.d) * u.w : ℕ)) ((↑(scale ^ (n-u.d) : ℕ) : ℝ) * t)
      (x * scale ^ n) := by
  rw [Nat.cast_mul]
  have a := ht.scale (b := ((scale ^ (n-u.d) : ℕ) : ℝ)) (by positivity)
  rwa [Nat.cast_pow, mul_left_comm _ x, ← pow_add, Nat.sub_add_cancel h, ← Nat.cast_pow] at a

lemma Fits.add (hu : Fits B L x u) (hv : Fits B L y v) : Fits B L (x+y) (u.add v) := by
  obtain ⟨f, ef, hf, ht⟩ := hu
  obtain ⟨g, eg, hg, hs⟩ := hv
  let n := max u.d v.d
  let a := scale ^ (n-u.d)
  let b := scale ^ (n-v.d)
  have pu : u.d ≤ n := le_max_left _ _
  have pv : v.d ≤ n := le_max_right _ _
  refine ⟨fun i => a * f i + b * g i, ?_, ?_, ?_⟩
  · rw [Coeff.combine, ← ef, ← eg]
    rfl
  · intro i
    have h₁ := (hf i).trans (Nat.mul_le_mul_right u.w pu)
    have h₂ := (hg i).trans (Nat.mul_le_mul_right v.w pv)
    refine (Nat.add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)).trans_eq ?_
    change _ = n * (a * u.w + b * v.w)
    ring
  · simp only [dot_add, dot_smul, Jet.add, Nat.cast_add, add_mul x y]
    exact (adjust n pu ht).add (adjust n pv hs)

lemma Fits.mul (hu : Fits B L x u) (hv : Fits B L y v) : Fits B L (x*y) (u.mul v) := by
  obtain ⟨f, ef, hf, ht⟩ := hu
  obtain ⟨g, eg, hg, hs⟩ := hv
  refine ⟨fun i => v.w * f i + u.w * g i, ?_, ?_, ?_⟩
  · rw [Coeff.combine, ← ef, ← eg]
    rfl
  · intro i
    refine (Nat.add_le_add (Nat.mul_le_mul_left v.w (hf i))
      (Nat.mul_le_mul_left u.w (hg i))).trans_eq ?_
    simp only [Jet.mul]
    ring
  · simp only [dot_add, dot_smul, Jet.mul, Nat.cast_mul, pow_add]
    rw [mul_mul_mul_comm x y]
    exact ht.mul hs

theorem Fits.decode (hu : Fits B L x u) (h : u.d * u.w < B) :
    Tangent u.w (dot (Coeff.get B u.g) L) (x * scale ^ u.d) := by
  obtain ⟨f, ef, hf, ht⟩ := hu
  have e : dot (Coeff.get B u.g) L = dot f L := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ef, Coeff.unpack (fun j => (hf j).trans_lt h) (Finset.mem_range.mp hi)]
  rwa [e]

end Jet

def E.jet (B : ℕ) (p : ℕ → ℕ) : E → Jet
  | .zero => ⟨0,0,0⟩
  | .one => ⟨0,1,0⟩
  | .digits n => ⟨n,numerator ^ n,0⟩
  | .var i => Jet.point B p i
  | .add a b => (a.jet B p).add (b.jet B p)
  | .mul a b => (a.jet B p).mul (b.jet B p)

theorem E.fits {p : ℕ → ℕ} {v : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hv : ∀ i, 0 < v i)
    (hL : ∀ i ≥ 21, direction p v i = 0) (B : ℕ) (e : E) :
    Jet.Fits B (direction p v) (e.eval v) (e.jet B p) := by
  induction e with
  | zero => exact Jet.Fits.const (by simp [eval])
  | one => exact Jet.Fits.const (by simp [eval])
  | digits n =>
    apply Jet.Fits.const
    rw [eval, δ, div_pow, div_mul_cancel₀ _ (pow_pos scale_pos n).ne', Nat.cast_pow]
  | var i => exact Jet.Fits.point hp hv hL i
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

end Shannon.Seven
