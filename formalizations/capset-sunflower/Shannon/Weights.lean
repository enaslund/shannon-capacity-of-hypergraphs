module

public import Shannon.Binary
public import Shannon.Signed

@[expose] public section

/-!
# Extending the simultaneous valuation to zero weights

A graph with all masses zero has value zero. To compare a graph with
a sum of two weight vectors, first do so when the combined mass at
each letter is positive. Add a uniform positive vector of arbitrarily
small mass to handle missing letters without any deletion assumption.
-/

noncomputable section
namespace Shannon.Tensor

structure Model (ι : Type) where
  H : Weak ι
  diag : ∀ i, H i i i

namespace Model

variable {ι : Type} [Fintype ι] {T : Graph} (M : Model ι) (V : Global T)

def graph (w : ι → ℝ) (hw : ∃ i, 0 < w i) : Graph :=
  ⟨⟨ι, M.H, M.diag, fun i => (w i).toNNReal⟩, by
    obtain ⟨i, hi⟩ := hw
    exact ⟨i, Real.toNNReal_pos.mpr hi⟩⟩

open Classical in
def price (w : ι → ℝ) : ℝ :=
  if hw : ∃ i, 0 < w i then V.val (M.graph w hw) else 0

lemma eq {w : ι → ℝ} (hw : ∃ i, 0 < w i) :
    M.price V w = V.val (M.graph w hw) := by rw [price, dite_eq_left hw]

lemma nonneg (w : ι → ℝ) : 0 ≤ M.price V w := by
  unfold price
  split
  · exact (V.pos _).le
  · exact le_rfl

/-- Relabeling letters preserves a lower bound if the weights agree and
each weak triple of images comes from a weak triple. -/
lemma relabel (f : ι → ι) {u v : ι → ℝ}
    (h : ∀ i j k, M.H (f i) (f j) (f k) → M.H i j k) (hw : ∀ i, v (f i) = u i) :
    M.price V u ≤ M.price V v := by
  by_cases hu : ∃ i, 0 < u i
  · obtain ⟨i, hi⟩ := hu
    rw [M.eq V ⟨i, hi⟩, M.eq V ⟨f i, by rwa [hw]⟩]
    exact V.transport _ _ ⟨f, h, fun j => congrArg Real.toNNReal (hw j)⟩
  rw [price, dite_eq_right hu]
  exact M.nonneg V _

lemma lower (w : ι → ℝ) (i : ι) : w i ≤ M.price V w := by
  rcases le_or_gt (w i) 0 with hi | hi
  · exact hi.trans (M.nonneg V w)
  rw [M.eq V ⟨i, hi⟩]
  simpa [graph, Real.coe_toNNReal _ hi.le] using V.singleton (M.graph w ⟨i, hi⟩) i

lemma upper {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    M.price V w ≤ ∑ i, w i := by
  unfold price
  split
  · refine (V.bounds _).2.trans ?_
    change (∑ i, ((w i).toNNReal : ℝ)) ≤ _
    exact Finset.sum_le_sum fun i _ => (Real.coe_toNNReal _ (hw i)).le
  · exact Finset.sum_nonneg (fun i _ => hw i)

lemma scale (w : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    M.price V (fun i => r * w i) = r * M.price V w := by
  by_cases h : ∃ i, 0 < r * w i
  · obtain ⟨i, hi⟩ := h
    have hr' : 0 < r := lt_of_le_of_ne hr (by rintro h; rw [← h, zero_mul] at hi; exact hi.false)
    have hw : ∃ i, 0 < w i := ⟨i, pos_of_mul_pos_right hi hr⟩
    let P := M.graph (fun i => r * w i) ⟨i, hi⟩
    let Q := Signed.product (Binary.atom r hr') (M.graph w hw)
    have hm (j : ι) : Q.val.mass ((), j) = P.val.mass j :=
      (Real.toNNReal_mul hr).symm
    rw [M.eq V (w := fun j => r * w j) ⟨i, hi⟩, M.eq V hw]
    have hq := V.multiply (Binary.atom r hr') (M.graph w hw) Q rfl
    rw [Binary.atom_price] at hq
    rw [← hq]
    apply le_antisymm
    · exact V.transport P Q ⟨fun j => ((), j), fun _ _ _ e => e.2, hm⟩
    · exact V.transport Q P ⟨Prod.snd, fun _ _ _ e => ⟨trivial, e⟩, fun j => (hm j.2).symm⟩
  rw [price, dite_eq_right h]
  rcases hr.eq_or_lt with h₀|hr'
  · rw [← h₀, zero_mul]
  · have hw : ¬ ∃ i, 0 < w i := fun ⟨i, hi⟩ => h ⟨i, mul_pos hr' hi⟩
    rw [price, dite_eq_right hw, mul_zero]

private lemma direct {w u v : ι → ℝ} (hu : ∃ i, 0 < u i) (hv : ∃ i, 0 < v i)
    (he : ∀ i, 0 < u i + v i) (hle : ∀ i, w i ≤ u i + v i) :
    M.price V w ≤ M.price V u + M.price V v := by
  by_cases hw : ∃ i, 0 < w i
  · let P := Binary.union (M.graph u hu) (M.graph v hv)
    have nz (i : ι) : ∃ t, 0 < (Binary.two (u i).toNNReal (v i).toNNReal).mass t := by
      by_cases h : 0 < u i
      · exact ⟨Sum.inl (), Real.toNNReal_pos.mpr h⟩
      · exact ⟨Sum.inr (), Real.toNNReal_pos.mpr (by linarith [he i])⟩
    let B (i : ι) : Graph := ⟨_, nz i⟩
    let D : Projection P.val (M.graph w hw).val (fun i => (B i).val) :=
      { map := fun i t => match t with
          | .inl _ => .inl i
          | .inr _ => .inr i
        projects := by
          intro i j k a b c h
          cases a <;> cases b <;> cases c <;>
            simp [P, graph, Binary.union, Weighted.pair] at h ⊢ <;> assumption
        within := by
          intro i a b c h
          cases a <;> cases b <;> cases c <;>
            simp [P, B, Binary.two, graph, Binary.union, Weighted.atom, Weighted.pair] at h ⊢
        weights := by intro i t; cases t <;> rfl }
    rw [M.eq V hw, M.eq V hu, M.eq V hv, ← Binary.union_price]
    refine V.quotient P _ B D (fun i => le_trans ?_ (Binary.two_bound V _ _ (nz i)))
    change ((w i).toNNReal : ℝ) ≤ _
    simp only [Real.coe_toNNReal']
    exact max_le ((hle i).trans (add_le_add (le_max_left ..) (le_max_left ..)))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  · rw [price, dite_eq_right hw]
    exact add_nonneg (M.nonneg V _) (M.nonneg V _)

variable [Nonempty ι]

private lemma perturb {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hd : 0 < δ) :
    M.price V (fun i => w i + δ) ≤ M.price V w + Fintype.card ι * δ := by
  by_cases h : ∃ i, 0 < w i
  · have hv : ∃ _ : ι, 0 < δ := ⟨Classical.arbitrary ι, hd⟩
    refine (M.direct V h hv (fun i => add_pos_of_nonneg_of_pos (hw i) hd)
      (fun i => le_rfl)).trans (add_le_add le_rfl ?_)
    simpa using M.upper V (w := fun _ => δ) (fun _ => hd.le)
  · push Not at h
    have eqw : w = fun _ => 0 := funext fun i => (h i).antisymm (hw i)
    simp only [eqw, zero_add]
    exact le_add_of_nonneg_of_le (M.nonneg V _) (by
      simpa using M.upper V (w := fun _ => δ) (fun _ => hd.le))

theorem combine {w u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hle : ∀ i, w i ≤ u i + v i) :
    M.price V w ≤ M.price V u + M.price V v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let n := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let δ := ε / (2 * n)
  have hd : 0 < δ := by unfold δ; positivity
  have h (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) : ∃ i, 0 < a i + δ :=
    ⟨Classical.arbitrary ι, add_pos_of_nonneg_of_pos (ha _) hd⟩
  have H := M.direct V (w := w) (u := fun i => u i + δ) (v := fun i => v i + δ)
    (h u hu) (h v hv) (fun i => by linarith [hu i, hv i]) (fun i => by linarith [hle i])
  have he : 2 * n * δ = ε := mul_div_cancel₀ _ (by positivity)
  unfold n at he
  linarith only [M.perturb V hu hd, M.perturb V hv hd, H, he]

theorem mono {w u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hle : ∀ i, w i ≤ u i) :
    M.price V w ≤ M.price V u := by
  have h := M.combine V hu (v := fun _ => 0) (fun _ => le_rfl)
    (w := w) (by simpa using hle)
  have hz : M.price V (fun _ => 0) ≤ 0 := by
    simpa using M.upper V (w := fun _ => 0) (fun _ => le_rfl)
  linarith

theorem mix {w u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ∀ i, w i ≤ a * u i + b * v i) :
    M.price V w ≤ a * M.price V u + b * M.price V v := by
  rw [← M.scale V u ha, ← M.scale V v hb]
  exact M.combine V (fun i => mul_nonneg ha (hu i)) (fun i => mul_nonneg hb (hv i)) hle

end Model
end Shannon.Tensor
