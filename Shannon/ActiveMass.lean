module

public import Shannon.ActiveTail
public import Shannon.Points

@[expose] public section

/-!
# Averaged quotient estimates

A bound for each child refers to the original total weight, so nested
estimates compose without conditioning on the size of a random class.
Point blocks can use another lower estimate inside the zero fiber.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {γ β ι : Type} [Fintype γ] [Fintype ι]
    {V : Global cap} {G : Model β} {s : Finset β} {w : β → ℝ}
    {L : β → Flag E} {d m : ℕ} {r t : ℝ} {P : γ → Flag E → Prop}

/-- Fraction of the original weight in expected value of a predicate. -/
def Mass (V : Global cap) (G : Model β) (L : β → Flag E) (s : Finset β) (w : β → ℝ)
    (P : γ → Flag E → Prop) (r : ℝ) :=
  r * (∑ i ∈ s, w i) ≤ 𝔼 a, cost V G w (keep L s (P a))

def Uniform (E : Type) [AddCommGroup E] [Module F E] [Finite E] (V : Global cap)
    (d : ℕ) (r : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System d G L s → (∀ i, 0 ≤ w i) → r * (∑ i ∈ s, w i) ≤ cost V G w s

theorem Valued.all [Nonempty γ] {χ : γ → Space E → Prop} (h : Valued V d χ r) :
    Uniform E V d r :=
  fun _ _ _ _ _ hs hw => h.unrestricted hs hw

omit [Finite E] in
lemma Mass.mono {Q : γ → Flag E → Prop} (h : Mass V G L s w P r)
    (sub : ∀ a i, i ∈ s → P a (L i) → Q a (L i)) : Mass V G L s w Q r := by
  apply le_trans h
  refine mean_le fun a => cost_mono _ _ _ fun i hi => ?_
  exact kept.mpr ⟨(kept.mp hi).1,sub a i (kept.mp hi).1 (kept.mp hi).2⟩

omit [Finite E] in
lemma Mass.weaken (h : Mass V G L s w P r) (hw : ∀ i, 0 ≤ w i) (he : t ≤ r) :
    Mass V G L s w P t :=
  (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun i _ => hw i)).trans h

lemma Mass.base (h : System d G L s) (hw : ∀ i, 0 ≤ w i) (ht : Uniform E V d t)
    (hp : ∀ i ∈ s, 𝔼 a, ind (P a (L i)) = r) :
    Mass V G L s w P (r*t) := by
  unfold Mass
  rw [mul_comm r,mul_assoc,← mass_mean w L s P hp,Finset.mul_expect]
  exact mean_le fun a => ht (h.sub (subset _ _ (P a))) hw

lemma Mass.free (V : Global cap) (h : System d G L s) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i ∈ s, 𝔼 a, ind (P a (L i)) = r)
    (no : ∀ a, ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s →
      P a (L i) → P a (L j) → P a (L k) → Edge (L i) (L j) (L k) → False) :
    Mass V G L s w P r := by
  unfold Mass
  rw [← mass_mean w L s P hp]
  apply mean_le
  intro a
  apply (h.sub (subset _ _ _)).free V hw
  intro i j k hi hj hk
  exact no a (kept.mp hi).1 (kept.mp hj).1 (kept.mp hk).1
    (kept.mp hi).2 (kept.mp hj).2 (kept.mp hk).2


omit [Finite E] in
lemma Mass.node [Nonempty γ] [Nonempty ι] (M : Model ι)
    (Q : ι → γ → Flag E → Prop) (u : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (child : ∀ j, Mass V G L s w (Q j) (u j))
    (hp : ∀ a j i, i ∈ s → Q j a (L i) → P a (L i))
    (cross : ∀ a x y z, ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s →
      Q x a (L i) → Q y a (L j) → Q z a (L k) → G.H i j k → M.H x y z) :
    Mass V G L s w P (M.price V u) := by
  let v (a : γ) (j : ι) := cost V G w (keep L s (Q j a))
  let m := ∑ i ∈ s, w i
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => hw i
  have hn (a : γ) (j : ι) : 0 ≤ v a j := cost_nonneg _ _ _ _
  have hb (j : ι) : m * u j ≤ 𝔼 a, v a j := (mul_comm _ _).trans_le (child j)
  unfold Mass
  rw [mul_comm,← M.scale V u hm]
  refine (M.mono V (fun _ => mean_nonneg _ (fun _ => hn _ _)) hb).trans ?_
  refine (price_mean V M v hn).trans (mean_le fun a => ?_)
  apply quotient V _ _ M _ (fun j => keep L s (Q j a)) (v a) hw _ _ (fun _ => le_rfl)
  · intro j i hi
    exact kept.mpr ⟨(kept.mp hi).1,hp a j i (kept.mp hi).1 (kept.mp hi).2⟩
  · intro x y z i j k hi hj hk
    exact cross a x y z (kept.mp hi).1 (kept.mp hj).1 (kept.mp hk).1
      (kept.mp hi).2 (kept.mp hj).2 (kept.mp hk).2

abbrev Vector (m : ℕ) := Fin m → Flags.F


lemma Mass.points [Nonempty γ] (h : System d G L s) (hw : ∀ i, 0 ≤ w i)
    (ht : Uniform E V d t) (Q : Vector m → γ → Flag E → Prop)
    (hp : ∀ a j i, i ∈ s → Q j a (L i) → P a (L i))
    (eq : ∀ j, ∀ i ∈ s, 𝔼 a, ind (Q j a (L i)) = r)
    (unique : ∀ a x y i, i ∈ s → Q x a (L i) → Q y a (L i) → x=y)
    (cross : ∀ a x y z, ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s →
      Q x a (L i) → Q y a (L j) → Q z a (L k) → Edge (L i) (L j) (L k) → x+y+z=0)
    (hr : 0 ≤ r) : Mass V G L s w P (r * Points.price V m t) := by
  rw [Points.price,← Model.scale _ V _ hr]
  apply Mass.node _ Q _ hw _ hp
  · intro a x y z i j k hi hj hk hx hy hz e
    rcases h.edges hi hj hk e with ⟨rfl,rfl⟩|g|g
    · exact .inl ⟨unique a _ _ _ hi hx hy,unique a _ _ _ hi hy hz⟩
    · exact .inr (cross a _ _ _ hi hj hk hx hy hz g)
    · exact .inr (by rw [add_right_comm]; exact cross a _ _ _ hi hk hj hx hz hy g)
  intro x
  by_cases ex : x=0
  · rw [Points.w,ite_eq_left ex]
    exact Mass.base h hw ht (eq x)
  rw [Points.w,ite_eq_right ex,mul_one]
  apply Mass.free V h hw (eq x)
  intro a i j k hi hj hk hx hy hz e
  have g := cross a _ _ _ hi hj hk hx hy hz e
  rw [double,zero_add] at g
  exact ex g


lemma Mass.nonzero [Nonempty γ] (h : System d G L s) (hw : ∀ i, 0 ≤ w i)
    (Q : Vector m → γ → Flag E → Prop)
    (hp : ∀ a j i, i ∈ s → Q j a (L i) → P a (L i))
    (eq : ∀ j, j ≠ 0 → ∀ i ∈ s, 𝔼 a, ind (Q j a (L i)) = r)
    (unique : ∀ a x y i, i ∈ s → Q x a (L i) → Q y a (L i) → x=y)
    (cross : ∀ a x y z, ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s →
      Q x a (L i) → Q y a (L j) → Q z a (L k) → Edge (L i) (L j) (L k) → x+y+z=0)
    (hr : 0 ≤ r) : Mass V G L s w P (r * Points.price V m 0) := by
  rw [Points.price,← Model.scale _ V _ hr]
  apply Mass.node _ Q _ hw _ hp
  · intro a x y z i j k hi hj hk hx hy hz e
    rcases h.edges hi hj hk e with ⟨rfl,rfl⟩|g|g
    · exact .inl ⟨unique a _ _ _ hi hx hy,unique a _ _ _ hi hy hz⟩
    · exact .inr (cross a _ _ _ hi hj hk hx hy hz g)
    · exact .inr (by rw [add_right_comm]; exact cross a _ _ _ hi hk hj hx hz hy g)
  intro x
  by_cases ex : x=0
  · unfold Mass
    rw [Points.w,ite_eq_left ex,mul_zero,zero_mul]
    exact mean_nonneg _ (fun _ => cost_nonneg _ _ _ _)
  rw [Points.w,ite_eq_right ex,mul_one]
  apply Mass.free V h hw (eq x ex)
  intro a i j k hi hj hk hx hy hz e
  have g := cross a _ _ _ hi hj hk hx hy hz e
  rw [double,zero_add] at g
  exact ex g

end Shannon.Layer.Active

