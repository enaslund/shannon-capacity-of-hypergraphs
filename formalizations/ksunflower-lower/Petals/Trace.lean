module

public import Petals.Separation

/-!
# From rank collisions to fractional codes

The initial rank varies over a short interval. The blocks are in reverse
order, so stripping off the last update is just taking the tail.
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Block
open Finset Real

abbrev Blocks (m N : ℕ) := Fin N → Word m

variable {m N k : ℕ} {K : ℝ}

def flatten (z : Blocks m N) : Word (N*m) :=
  Function.uncurry z ∘ finProdFinEquiv.symm

@[simp] lemma flatten_at (z : Blocks m N) (j : Fin N) (l : Fin m) :
    flatten z (finProdFinEquiv (j,l)) = z j l := by simp [flatten]

lemma flatten_injective : Function.Injective (flatten (m := m) (N := N)) := by
  intro z w h
  funext j l
  simpa using congrFun h (finProdFinEquiv (j,l))

namespace Parameters

variable (P : Parameters K m)

def Trace : {N : ℕ} → Blocks m N → ℝ → Prop
  | 0, _, y => 0 ≤ y ∧ y ≤ 1/500
  | _+1, z, y => ∃ t, Trace (Fin.tail z) t ∧ P.Good (z 0) ∧ y = P.F (z 0) t

lemma trace_bound {z : Blocks m N} {y : ℝ} (h : P.Trace z y) : |y| ≤ K/36 := by
  induction N generalizing y with
  | zero =>
    rw [Trace] at h
    rw [abs_of_nonneg h.1]
    linarith [P.large]
  | succ N ih =>
    rw [Trace] at h
    obtain ⟨t,ht,hg,rfl⟩ := h
    exact P.closed hg (ih ht)

lemma sound {ι : Type} {s : Finset ι} {μ R : ι → ℝ} {Z : ι → Blocks m N}
    (hm : ∀ i ∈ s, 0 < μ i) (hk : ∑ i ∈ s, μ i = K)
    (hw : ∀ j, Fits s μ fun i => Z i j) (ht : ∀ i ∈ s, P.Trace (Z i) (R i)) :
    Balanced K s μ R ∧
      ((∀ i ∈ s, ∀ d ∈ s, R i = R d) → ∀ i ∈ s, ∀ d ∈ s, Z i = Z d) := by
  induction N generalizing R with
  | zero =>
    simp only [Trace] at ht
    refine ⟨?_, fun _ _ _ _ _ => funext fun j => Fin.elim0 j⟩
    intro a ha l hl _
    calc
      _ ≤ ∑ i ∈ s, l^2 * μ i := by
        apply sum_le_sum
        intro i hi
        rw [mul_comm (l^2)]
        apply mul_le_mul_of_nonneg_left _ (hm i hi).le
        apply (min_le_right _ _).trans
        exact mul_le_of_le_one_right (sq_nonneg _) (max_le
          (by linarith [(ht a ha).2,(ht i hi).1]) zero_le_one)
      _ ≤ _ := by rw [← mul_sum,hk]; exact le_add_of_nonneg_right (by positivity)
  | succ N ih =>
    simp only [Trace] at ht
    choose! T hT hg he using ht
    obtain ⟨hb,hc⟩ := ih (Z := fun i => Fin.tail (Z i)) (fun j => hw j.succ) hT
    have hr := fun i hi => P.trace_bound (hT i hi)
    have h₁ := P.balanced_step hm hr hg hb (hw 0)
    constructor
    · intro a ha l hl hl1
      refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (h₁ a ha l hl hl1)
      rw [he a ha,he i hi]
    · intro h
      have hz := P.no_split hm hk hr hg hb (hw 0) fun i hi d hd => by
        rw [← he i hi, ← he d hd,h i hi d hd]
      have heq (i) (hi : i ∈ s) (d) (hd : d ∈ s) : T i = T d := by
        have hu := h i hi d hd
        rw [he i hi, he d hd, hz i hi d hd] at hu
        rcases lt_trichotomy (T i) (T d) with h|h|h
        · exact ((P.strict (hg d hd) (hr d hd) (hr i hi) h).ne hu).elim
        · exact h
        · exact ((P.strict (hg d hd) (hr i hi) (hr d hd) h).ne hu.symm).elim
      intro i hi d hd
      funext j
      cases j using Fin.cases with
      | zero => exact hz i hi d hd
      | succ j => exact congrFun (hc heq i hi d hd) j

lemma overlap (Q : Parameters k m) (hlen : 0 < N*m) (A : Finset (Blocks m N)) (y : ℝ)
    (hy : ∀ z ∈ A, Q.Trace z y) : (A.card : ℝ) ≤ fracSF k 1 1 ^ (N*m) := by
  have hcode : FractionalCode k (A.image flatten) := by
    intro ι s x μ hx hm hk hw i hi d hd
    choose! Z hZ he using fun a ha => mem_image.mp (hx a ha)
    have hc (j) : Fits s μ fun a => Z a j := by
      intro l
      rcases hw (finProdFinEquiv (j,l)) with h|h
      · left
        exact fun a ha => by simpa [← he a ha] using h a ha
      right
      refine le_trans (le_of_eq (sum_congr rfl fun a ha => ?_)) h
      rw [← he a ha, flatten_at]
    have hh := (Q.sound hm hk hc (fun a ha => hy _ (hZ a ha))).2 (fun _ _ _ _ => rfl)
    rw [← he i hi, ← he d hd, hh i hi d hd]
  simpa [card_image_of_injective _ flatten_injective] using frac_card_le_pow hlen hcode

end Parameters
end Shannon.Petals.Block
