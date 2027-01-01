module

public import Shannon.Compact
public import Shannon.Union

@[expose] public section

/-!
# Products and quotients for a common valuation

A block of value at least w can supply a quotient letter of weight w.
To pass from a finite family to the global valuation, first multiply
all the proposed weights by r with 0 < r < 1. The inequalities on the
blocks become strict, so they still hold for nearby valuations.
We get r V(Q) ≤ V(P) for every such r, hence V(Q) ≤ V(P).
-/

noncomputable section
namespace Shannon.Tensor

open Set

namespace Global
variable {T : Graph} (V : Global T)

private theorem strict (P Q : Graph) (B : Q.val.Letter → Graph)
    (D : Projection P.val Q.val (fun i => (B i).val)) (r : ℝ) (hr : 0 < r)
    (h : ∀ i, r * (Q.val.mass i : ℝ) < V.val (B i)) :
    r * V.val Q ≤ V.val P := by
  classical
  let s := insert P (insert Q (Finset.univ.image B))
  let pre := fun v : Graph → ℝ => ∀ i, r * (Q.val.mass i : ℝ) < v (B i)
  let post := fun v : Graph → ℝ => r * v Q ≤ v P
  have hopen : IsOpen {v | pre v} := by
    change IsOpen {v : Graph → ℝ | ∀ i, r * (Q.val.mass i : ℝ) < v (B i)}
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const (continuous_apply _))
  have hc : IsClosed {v | pre v → post v} := by
    have he : {v | pre v → post v} = {v | pre v}ᶜ ∪ {v | post v} := by
      ext
      simp [imp_iff_not_or]
    rw [he]
    exact hopen.isClosed_compl.union
      (isClosed_le (continuous_const.mul (continuous_apply Q)) (continuous_apply P))
  suffices hh : ∀ v ∈ localPrices T s, pre v → post v from
    V.closed (P := fun v => pre v → post v) s hc hh h
  rintro v ⟨n, X, t, A, _, mem, he⟩ hv
  obtain ⟨p, rfl⟩ := mem P (by simp [s])
  obtain ⟨q, rfl⟩ := mem Q (by simp [s])
  have hm : ∀ i, ∃ k, X k = B i :=
    fun i => mem (B i) (by simp [s])
  choose b hb using hm
  have E : Blocks (underlying X) p q b := by
    unfold Blocks
    have hfun : (fun i => underlying X (b i)) = fun i => (B i).val :=
      funext (fun i => congrArg Subtype.val (hb i))
    erw [hfun]
    exact D
  change r * v (X q) ≤ v (X p)
  rw [he, he]
  apply E.quotient_scaled (positive X) A r hr
  intro i
  erw [← he, hb i]
  exact (hv i).le

/-- The full overlapping quotient inequality for nonzero graphs. -/
theorem quotient (P Q : Graph) (B : Q.val.Letter → Graph)
    (D : Projection P.val Q.val (fun i => (B i).val))
    (h : ∀ i, (Q.val.mass i : ℝ) ≤ V.val (B i)) : V.val Q ≤ V.val P := by
  by_contra! h'
  have hv := V.pos Q
  obtain ⟨r, hr, hr'⟩ := exists_between ((div_lt_one hv).2 h')
  have hp := (div_pos (V.pos P) hv).trans hr
  apply (div_lt_iff₀ hv).mp hr |>.not_ge
  exact V.strict P Q B D r hp (fun i =>
    (mul_le_mul_of_nonneg_left (h i) hp.le).trans_lt
      (mul_lt_of_lt_one_left (V.pos _) hr'))

end Global
end Shannon.Tensor

/-!
## The simultaneous valuation on products, quotients, and disjoint unions
-/

namespace Shannon.Tensor.Global

variable {T : Graph} (V : Global T)

theorem additive (g h k : Graph) (hk : k.val = g.val.pair false h.val) :
    V.val k = V.val g + V.val h := by
  classical
  refine V.closed (P := fun v => v k = v g + v h) {g, h, k}
    (isClosed_eq (continuous_apply _) (by fun_prop)) ?_
  rintro v ⟨n, X, t, A, _, mem, he⟩
  obtain ⟨i, rfl⟩ := mem g (by simp)
  obtain ⟨j, rfl⟩ := mem h (by simp)
  obtain ⟨l, rfl⟩ := mem k (by simp)
  rw [he, he, he]
  exact Shannon.Tensor.union (positive X) A i j l hk

end Shannon.Tensor.Global
