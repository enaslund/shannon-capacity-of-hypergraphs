module

public import Corners.Coding.Types

/-! # Rotate three copies of a common type to balance the axes -/

@[expose] public section
noncomputable section
namespace Corners.Coding
open Finset
open scoped Classical

variable {A I J T V : Type} {n : ℕ} {s : Finset (Fin n → A)}

lemma SubProb.pull {f : V → ℝ} (hf : SubProb f) {g : I → V} (hg : Function.Injective g) :
    SubProb (fun i => f (g i)) := by
  refine ⟨fun i => hf.nn _,fun t => ?_⟩
  have h := hf.bound (t.image g)
  rwa [sum_image hg.injOn] at h

abbrev Batch (s : Finset (Fin n → A)) := Axis → ↥s
abbrev Slots (n : ℕ) := Axis × Fin n

def rotate (s : Finset (Fin n → A)) (Y : Axis → A → J → T) :
    Axis → Batch s → Slots n × J → T :=
  fun l i p => Y (l+p.1.1) ((i p.1.1).val p.1.2) p.2

theorem Balanced.rotate [AddCommMonoid T] {Y : Axis → A → J → T}
    (h : Balanced Y) (s : Finset (Fin n → A)) : Balanced (rotate s Y) := by
  intro i
  funext p
  let z := (i p.1.1).val p.1.2
  have e : (∑ l : Axis, Y (l+p.1.1) z) = ∑ l, Y l z :=
    Equiv.sum_comp (Equiv.addRight p.1.1) (fun l => Y l z)
  rw [Fin.sum_univ_three,Fin.sum_univ_three,h] at e
  exact congrFun e p.2

theorem rotate_inj {Z : Axis → A → J → T}
    (hi : Function.Injective (triple Z)) :
    Function.Injective (triple (rotate s Z)) := by
  intro u v h
  funext r
  apply Subtype.ext
  funext t
  apply hi
  funext a j
  have e := congrFun (congrFun h (a-r)) ((r,t),j)
  simpa only [triple,rotate,sub_add_cancel] using e

lemma rotate_energy [Fintype A] [Fintype J] (Y : Axis → A → J → ℤ)
    (u : ↥s) (h : ∀ i : ↥s, hist i.val = hist u.val) (i j : Batch s) :
    energy (rotate s Y) i = energy (rotate s Y) j := by
  simp only [energy, Fintype.sum_prod_type,rotate]
  apply sum_congr rfl
  intro r _
  exact hist_sum ((h (i r)).trans (h (j r)).symm)
    (fun z => ∑ t, (Y (0+r) z t - Y (1+r) z t)^2)

variable [Fintype A]

def mass (w : Axis → A → ℝ) (u : Fin n → A) := ∏ l, ∏ j, w l (u j)

omit [Fintype A] in
lemma mass_nn {w : Axis → A → ℝ} (h : ∀ l a, 0 ≤ w l a) (u : Fin n → A) :
    0 ≤ mass w u := prod_nonneg fun _ _ => prod_nonneg fun _ _ => h _ _

theorem rotate_cost {U : Type} (Y : Axis → A → J → ℤ) {X : Axis → A → V}
    {w : Axis → A → ℝ} (hw : ∀ l, Cost (X l) (Y l) (w l))
    (u : ↥s) (h : ∀ i : ↥s, hist i.val = hist u.val)
    (l : Axis) (P : Batch s → U)
    (hp : ∀ i j, P i = P j → ∀ r t, X (l+r) ((i r).val t) = X (l+r) ((j r).val t)) :
    Cost P (rotate s Y l) (fun _ => mass w u.val) := by
  refine ⟨fun _ => mass_nn (fun l => (hw l).1) _,fun i => ?_⟩
  choose f hf he using fun p : Slots n => (hw (l+p.1)).2 ((i p.1).val p.2)
  have hi : Function.Injective (fun g : Slots n × J → ℤ => fun r j => g (r,j)) := by
    intro x y e
    exact funext fun p => congrFun (congrFun e p.1) p.2
  refine ⟨_, (SubProb.pi hf).pull hi,fun j hj => ?_⟩
  have e : mass w u.val = ∏ p : Slots n, w (l+p.1) ((j p.1).val p.2) := by
    rw [Fintype.prod_prod_type]
    apply Eq.trans (Equiv.prod_comp (Equiv.addLeft l) (fun r => ∏ t, w r (u.val t))).symm
    exact prod_congr rfl fun r _ => hist_prod (h (j r)).symm (w (l+r))
  rw [e]
  exact prod_le_prod₀ (fun p _ => (hw _).1 _) fun p _ => he p _ (hp j i hj p.1 p.2)

end Corners.Coding
