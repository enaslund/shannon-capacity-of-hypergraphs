module

public import Shannon.Paired

@[expose] public section

/-!
# Initial roles and the final one-coordinate step
-/
noncomputable section
namespace Shannon.Schedule
open Tensor (Graph Global)
open Region

variable {T : Graph} (V : Global T) {a b c t : ℝ}

private lemma cost_eq (ha : 0 < a) :
    signedCost V a b c = V.val (Signed.signed a.toNNReal b.toNNReal c.toNNReal
      (Real.toNNReal_pos.mpr ha)) := by
  rw [signedCost,Target.signed.eq V ⟨0,ha⟩]
  congr 1
  apply Subtype.ext
  have h : (fun i : Fin 3 => (![a,b,c] i).toNNReal) =
      (fun i : Fin 3 => if i = 0 then a.toNNReal else
        if i = 1 then b.toNNReal else c.toNNReal) := by
    funext i
    fin_cases i <;> rfl
  simp [Signed.signed,Weighted.signed,Tensor.Model.graph,Target.signed,h]

lemma terminal (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    Binary.S V (t*c) (t*a+b) ≤ Binary.s V t * signedCost V a b c := by
  have H := V.signed_step t.toNNReal a.toNNReal b.toNNReal c.toNNReal
    (Real.toNNReal_pos.mpr ht) (Real.toNNReal_pos.mpr ha)
    (Real.toNNReal_pos.mpr hb) (Real.toNNReal_pos.mpr hc)
  have left := Binary.value V (a := t*c) (b := t*a+b) (by positivity)
    (g := Signed.sun (t.toNNReal*c.toNNReal) (t.toNNReal*a.toNNReal+b.toNNReal)
      (by simp [Real.toNNReal_pos, ht,hc]))
    (by rw [Real.toNNReal_add (mul_pos ht ha).le hb.le,
      Real.toNNReal_mul ht.le,Real.toNNReal_mul ht.le]; rfl)
  refine le_trans (Target.signed.lower V
    ![a,Binary.S V (t*c) (t*a+b),V.val (Signed.sun (t.toNNReal*b.toNNReal) c.toNNReal
      (by simp [Real.toNNReal_pos,ht,hb]))] 1) ?_
  rw [← left,cost_eq V ha]
  exact (cost_eq V ha).le.trans H

lemma shell_left {e d : ℝ} (he : 0 < e) (hd : 0 < d) (v : ℕ → ℝ) :
    (marked a e d).Arm v V ∅ none 1 (Binary.S V e d) := by
  let B := marked a e d
  let p (i : Fin 2) (x : Base.Raw (Fin 4)) := x = (i.castSucc.succ,∅)
  have first : Has V (B.host v) (p 0) e :=
    point (x := (1,∅)) rfl he (by simp [Base.host,B,marked])
  have second : Has V (B.host v) (p 1) d :=
    point (x := (2,∅)) rfl hd (by simp [Base.host,B,marked])
  apply pair (s := true) first second
  · rintro _ rfl
    exact ⟨Finset.empty_subset _,rfl⟩
  · rintro _ rfl
    exact ⟨Finset.empty_subset _,rfl⟩
  have mem (i : Fin 2) (x) (hx : ![p 0,p 1] i x) : p i x := by fin_cases i <;> exact hx
  intro i j k x y z hx hy hz h
  obtain rfl := mem i x hx
  obtain rfl := mem j y hy
  obtain rfl := mem k z hz
  have aux : ∀ i j k : Fin 2, Seeds.H i.castSucc.succ j.castSucc.succ k.castSucc.succ →
      S2 i j k := by unfold Seeds.H S2; decide +kernel
  exact aux _ _ _ h.1

end Shannon.Schedule
