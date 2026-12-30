module

public import Shannon.Global
public import Shannon.Union

@[expose] public section

/-!
# The simultaneous valuation on products, quotients, and disjoint unions
-/

noncomputable section
namespace Shannon.Tensor.Global

variable {T : Graph} (V : Global T)

theorem additive (g h k : Graph) (hk : k.val = g.val.pair false h.val) :
    V.val k = V.val g + V.val h := by
  classical
  refine V.closed (P := fun v => v k = v g + v h) {g,h,k}
    (isClosed_eq (continuous_apply _) (by fun_prop)) ?_
  rintro v ⟨n,X,t,A,_,mem,he⟩
  obtain ⟨i,rfl⟩ := mem g (by simp)
  obtain ⟨j,rfl⟩ := mem h (by simp)
  obtain ⟨l,rfl⟩ := mem k (by simp)
  rw [he,he,he]
  exact Shannon.Tensor.union (positive X) A i j l hk

end Shannon.Tensor.Global
