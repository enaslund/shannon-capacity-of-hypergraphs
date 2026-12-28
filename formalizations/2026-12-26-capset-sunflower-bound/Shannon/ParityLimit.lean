module

public import Shannon.ParityCost

@[expose] public section

/-!
# Passing finite comparisons to a limit

Subadditivity bounds any change in a valuation by the sum of the
changes of weights. A single continuity statement handles all
ordered, ternary and signed comparisons.
-/

noncomputable section
namespace Shannon
open Tensor Target Filter
open scoped Topology

namespace Tensor.Model

variable {ι : Type} [Fintype ι] [Nonempty ι] (M : Model ι)
  {T : Graph} (V : Global T)

lemma perturbation {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    M.price V y ≤ M.price V x + ∑ i, |y i-x i| := by
  have hd (i : ι) : 0 ≤ |y i-x i| := abs_nonneg _
  apply le_trans _ (add_le_add le_rfl (M.upper V hd))
  exact M.combine V hx hd fun i => by linarith [le_abs_self (y i-x i)]

lemma tendsto_price {x : ℕ → ι → ℝ} {y : ι → ℝ}
    (hx : ∀ᶠ n in atTop, ∀ i, 0 ≤ x n i)
    (h : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => M.price V (x n)) atTop (𝓝 (M.price V y)) := by
  have hy : ∀ i, 0 ≤ y i :=
    fun i => ge_of_tendsto (h i) (hx.mono fun _ hn => hn i)
  have d : Tendsto (fun n => ∑ i, |x n i - y i|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      ((h i).sub_const (y i)).abs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := M.price V y)).sub d)
    (by simpa using (tendsto_const_nhds (x := M.price V y)).add d)
  · filter_upwards [hx] with n hn
    rw [sub_le_iff_le_add]
    simpa only [abs_sub_comm] using M.perturbation V (y := y) hn
  · exact Eventually.of_forall fun _ => M.perturbation V hy

end Tensor.Model

namespace Parity

variable {T : Graph} {V : Global T} {D : Board} {J : Mask}
  {k : Digit} {a b : ℝ}

lemma down (h : Price V D J k a) (hb : 0 < b) (e : b ≤ a) : Price V D J k b := by
  obtain ⟨_,X,hX,f⟩ := h
  exact ⟨hb,X,e.trans hX,f⟩

/-- Padded boards use positions from w onwards for the ordered blocks. -/
def pad (w : ℕ) (D : Board) (v : ℝ) : Board := fun i =>
  if i < w then D i else ⟨false,if 0 < v then v else 1, by split <;> positivity⟩

def span (w : ℕ) (J : Mask) (m : ℕ) := J ∪ Finset.Ico w (w+m)

lemma span_zero (w : ℕ) (J : Mask) : span w J 0 = J := by simp [span]

lemma span_succ (w : ℕ) (J : Mask) (m : ℕ) :
    span w J (m+1) = insert (w+m) (span w J m) := by
  ext i
  simp only [span,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert]
  by_cases h : i ∈ J <;> simp [h]
  omega

lemma span_fresh {w} (h : ∀ i ∈ J, i < w) (m : ℕ) : w+m ∉ span w J m := by
  simp [span]
  intro e
  have := h _ e
  omega

lemma old_price {w} (hw : ∀ i ∈ J, i < w) (u : ℝ) :
    Price V (pad w D u) J k a ↔ Price V D J k a := by
  have agree (i) (hi : i ∈ J) : pad w D u i = D i := ite_eq_left (hw i hi)
  have change (B C : Board) (he : ∀ i ∈ J, B i = C i) (h : Price V B J k a) :
      Price V C J k a := by
    apply h.embed id
    · intro x e
      refine ⟨fun i hi => ?_,e.2⟩
      have g := e.1 i hi
      rw [← he i g.1]
      exact g
    · intro x y z e f g r i
      by_cases hi : i ∈ J
      · rw [he i hi]
        exact r i
      have z₂ : ∀ x, part B J k x → x i = 2 := fun x hx => by
        by_contra hn
        exact hi (hx.1 i hn).1
      rw [z₂ y f,z₂ z g,← z₂ x e]
      exact refl B J _ _
    · exact fun x _ => Finset.prod_congr rfl fun i hi => by rw [he i hi]; rfl
  exact ⟨change _ _ agree,change _ _ fun i hi => (agree i hi).symm⟩

lemma pad_bill {w} (V : Global T) (D : Board) (h : ∀ i ∈ J, i < w) {u : ℝ} (hu : 0 < u)
    (m : ℕ) : bill V (pad w D u) (span w J m) = bill V D J * S V u 1 ^ m := by
  induction m with
  | zero =>
    rw [span_zero,pow_zero,mul_one]
    exact Finset.prod_congr rfl fun i hi => by simp [pad,h i hi]
  | succ m ih =>
    rw [span_succ,bill,Finset.prod_insert (span_fresh h m)]
    change _ * bill V _ _ = _
    rw [ih,pow_succ]
    have e : (pad w D u (w+m)).fee V = S V u 1 := by simp [pad,hu,Site.fee]
    rw [e]
    ring

end Parity
end Shannon
