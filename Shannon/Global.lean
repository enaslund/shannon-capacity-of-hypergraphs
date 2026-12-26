module

public import Shannon.Compact
public import Shannon.Quotient

@[expose] public section

/-!
# Quotient recursion for the simultaneous valuation

The block maps need not have disjoint images. Every assignment of
labels is required to take a weak triple to a weak triple. Shrinking all
quotient weights by a common factor makes feasibility open. This allows
the finite-family result to pass to the compact limit even when a block
price is exactly the proposed weight.
-/

noncomputable section
namespace Shannon.Tensor

open Set

/-- A quotient with an arbitrary family of weighted letters as blocks. -/
structure Projection (P Q : Weighted) (B : Q.Letter → Weighted) where
  map : ∀ i, (B i).Letter → P.Letter
  projects : ∀ i j k x y z, P.H (map i x) (map j y) (map k z) → Q.H i j k
  within : ∀ i x y z, P.H (map i x) (map i y) (map i z) → (B i).H x y z
  weights : ∀ i x, P.mass (map i x) = (B i).mass x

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
  rintro v ⟨n,X,t,A,_,mem,he⟩ hv
  obtain ⟨p,rfl⟩ := mem P (by simp [s])
  obtain ⟨q,rfl⟩ := mem Q (by simp [s])
  have hm : ∀ i, ∃ k, X k = B i :=
    fun i => mem (B i) (by simp [s])
  choose b hb using hm
  have D' : Projection (underlying X p) (underlying X q)
      (fun i => underlying X (b i)) := by
    have hfun : (fun i => underlying X (b i)) = fun i => (B i).val :=
      funext (fun i => congrArg Subtype.val (hb i))
    erw [hfun]
    exact D
  let E : Blocks (underlying X) p q b := ⟨D'.map,D'.projects,D'.within,D'.weights⟩
  change r * v (X q) ≤ v (X p)
  rw [he,he]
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
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_one hv).2 h')
  have hp := (div_pos (V.pos P) hv).trans hr
  apply (div_lt_iff₀ hv).mp hr |>.not_ge
  exact V.strict P Q B D r hp (fun i =>
    (mul_le_mul_of_nonneg_left (h i) hp.le).trans_lt
      (mul_lt_of_lt_one_left (V.pos _) hr'))

end Global
end Shannon.Tensor
