module

public import Shannon.Squares

/-!
# Two-variable sections of a valuation

The arm letters together cost exactly their common weight. Thus the
two-argument sections lie between the maximum and the sum. These bounds
and the mixture inequality will also give supporting forms.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- The same laws apply to B, F and the three-arm section. -/
structure Gauge (P : ℝ → ℝ → ℝ) : Prop where
  left : ∀ x y, x ≤ P x y
  right : ∀ x y, y ≤ P x y
  upper : ∀ {x y}, 0 ≤ x → 0 ≤ y → P x y ≤ x + y
  scale : ∀ {r}, 0 ≤ r → ∀ x y, P (r*x) (r*y) = r * P x y
  mix : ∀ {r s x y u v a b}, 0 ≤ r → 0 ≤ s → x ≤ r*u+s*a → y ≤ r*v+s*b →
    P x y ≤ r * P u v + s * P a b

namespace Gauge
variable {P : ℝ → ℝ → ℝ} (G : Gauge P)
include G

lemma flip : Gauge (fun x y => P y x) where
  left x y := G.right y x
  right x y := G.left y x
  upper hx hy := (G.upper hy hx).trans_eq (add_comm _ _)
  scale hr x y := G.scale hr y x
  mix hr hs h k := G.mix hr hs k h

lemma zero_left {x : ℝ} (h : 0 ≤ x) : P 0 x = x :=
  ((G.upper le_rfl h).trans_eq (zero_add x)).antisymm (G.right 0 _)

lemma zero_right {x : ℝ} (h : 0 ≤ x) : P x 0 = x := G.flip.zero_left h

lemma mono {x y z w : ℝ} (hx : x ≤ z) (hy : y ≤ w) : P x y ≤ P z w := by
  simpa using G.mix (x := x) (y := y) (u := z) (v := w) (a := z) (b := w)
    zero_le_one le_rfl (by simpa) (by simpa)

lemma subadd (x y z w : ℝ) : P (x+z) (y+w) ≤ P x y + P z w := by
  simpa using G.mix (u := x) (v := y) (a := z) (b := w)
    zero_le_one zero_le_one le_rfl le_rfl

lemma perturb (x y z w : ℝ) : P x y ≤ P z w + (|x-z| + |y-w|) := by
  refine (G.mono (show x ≤ z + |x-z| by linarith [le_abs_self (x-z)])
    (show y ≤ w + |y-w| by linarith [le_abs_self (y-w)])).trans ?_
  exact (G.subadd _ _ _ _).trans (add_le_add le_rfl (G.upper (abs_nonneg _) (abs_nonneg _)))

lemma tendsto {α : Type*} {l : Filter α} {f g : α → ℝ} {x y : ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => P (f i) (g i)) l (𝓝 (P x y)) := by
  have d : Tendsto (fun i => |f i-x| + |g i-y|) l (𝓝 0) := by
    simpa using (hf.sub_const x).abs.add (hg.sub_const y).abs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := P x y)).sub d)
    (by simpa using (tendsto_const_nhds (x := P x y)).add d)
  · intro i
    rw [sub_le_iff_le_add]
    simpa only [abs_sub_comm] using G.perturb x y (f i) (g i)
  · exact fun _ => G.perturb _ _ x y

lemma continuous {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => P (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i => G.tendsto (hf.tendsto i) (hg.tendsto i)

end Gauge

namespace Valuation
variable (V : Valuation)

private def equal (k : ℕ) (a b : ℝ) :=
  (arms (k+1)).price V (fun i => if i = 0 then a else b)

private lemma equal_gauge (k : ℕ) : Gauge (V.equal k) where
  left a b := (arms (k+1)).lower V (fun i => if i = 0 then a else b) 0
  right a b := by
    have h := (arms (k+1)).lower V (fun i => if i = 0 then a else b) (Fin.succ 0)
    simpa [equal] using h
  upper {a b} ha hb := by
    let f (i : Fin (k+1+1)) : Fin 2 := if i = 0 then 0 else 1
    have h : V.equal k a b ≤ (discrete (Fin 2)).price V ![a,b] := by
      apply (arms _).map V f
      · intro i j l
        simp only [discrete, arms, Ak, f]
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hl : l = 0 <;>
          simp [hi, hj, hl]
      · intro i; by_cases h : i = 0 <;> simp [f,h]
    rw [discrete_price V _ (by intro i; fin_cases i <;> assumption), Fin.sum_univ_two] at h
    exact h
  scale {r} hr x y := by
    unfold equal
    rw [← Model.scale _ V _ hr]
    congr 1
    funext i
    split <;> rfl
  mix hr hs hx hy := by
    apply Model.mix _ V hr hs
    intro i
    split <;> assumption

lemma B_gauge : Gauge V.B := by
  rw [show V.B = V.equal 0 by
    funext a b; unfold B equal; congr 1; funext i; fin_cases i <;> rfl]
  exact V.equal_gauge 0

lemma F_gauge : Gauge V.F := by
  rw [show V.F = V.equal 1 by
    funext a b; unfold F A equal; congr 1; funext i; fin_cases i <;> rfl]
  exact V.equal_gauge 1

lemma three_gauge : Gauge V.three := by
  rw [show V.three = V.equal 2 by
    funext a b; unfold three equal; congr 1; funext i; fin_cases i <;> rfl]
  exact V.equal_gauge 2

lemma A_mono {a b c x y z : ℝ} (h : a ≤ x) (i : b ≤ y) (j : c ≤ z) :
    V.A a b c ≤ V.A x y z := by
  apply Model.mono
  intro i; fin_cases i <;> assumption

lemma A_swap_le (a b c : ℝ) : V.A a b c ≤ V.A a c b := by
  apply (arms 2).map V ![0,2,1]
  · change ∀ i j k : Fin 3, Ak 2 _ _ _ → Ak 2 i j k
    decide
  · intro i; fin_cases i <;> exact le_rfl

lemma A_swap (a b c : ℝ) : V.A a b c = V.A a c b :=
  (V.A_swap_le a b c).antisymm (V.A_swap_le a c b)

lemma average (a b c : ℝ) : V.F a ((b+c)/2) ≤ V.A a b c := by
  have h : V.F a ((b+c)/2) ≤ 1/2 * V.A a b c + 1/2 * V.A a c b := by
    apply Model.mix _ _ (by norm_num) (by norm_num)
    intro i; fin_cases i <;> simp <;> linarith
  rw [V.A_swap a c b] at h
  linarith

lemma A_scale {r : ℝ} (hr : 0 ≤ r) (a b c : ℝ) :
    V.A (r*a) (r*b) (r*c) = r * V.A a b c := by
  unfold A
  rw [← Model.scale _ V _ hr]
  congr 1
  funext i; fin_cases i <;> rfl

lemma B_le_A (a b c : ℝ) : V.B a b ≤ V.A a b c := by
  apply (arms 1).map V ![0,1]
  · dsimp [arms]; decide
  · intro i; fin_cases i <;> exact le_rfl

lemma binary_face (a b : ℝ) : V.B a b = V.A a b 0 := by
  refine (V.B_le_A _ _ _).antisymm ?_
  let X := (arms 1).graph ![a,b]
  let Y := (arms 2).graph ![a,b,0]
  let f : Fin 3 → Fin 2 ⊕ Unit := ![.inl 0, .inl 1, .inr ()]
  have h : V.val Y ≤ V.val (X.sum (Weighted.atom 0)) := by
    apply V.transport f
    · intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [X,Y, f, Model.graph, Weighted.sum, Weighted.atom, arms, Ak]
    · intro i
      fin_cases i <;> simp [X, Y, f, Weighted.sum, Weighted.atom, Model.graph]
  rwa [V.additive, V.atom, NNReal.coe_zero, add_zero] at h

end Valuation
end Shannon
