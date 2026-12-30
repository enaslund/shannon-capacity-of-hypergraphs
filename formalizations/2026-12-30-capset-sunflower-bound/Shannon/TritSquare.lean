module

public import Shannon.TritLine

@[expose] public section

/-!
# Quotients of a ternary square

Project two independent ternary factors to the difference of their
letters. Each fiber is again a ternary line. Reversing the second
factor gives the sum projection as well.
-/

noncomputable section
namespace Shannon.Axial.Trit
open Tensor Target

variable {T : Graph} (V : Global T) {a b c d e f : ℝ}

private theorem project {u v : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ternary.price V (fun j => ternary.price V (fun i => u i * v (i+j))) ≤
    ternary.price V u * ternary.price V v := by
  let w := fun (j i : Fin 3) => u i * v (i+j)
  have hw (i j) : 0 < w j i := mul_pos (hu _) (hv _)
  let z (j : Fin 3) := ternary.price V (w j)
  have hz (j) : 0 < z j := (hw 0 j).trans_le (ternary.lower V _ 0)
  let X := ternary.graph u ⟨0,hu 0⟩
  let Y := ternary.graph v ⟨0,hv 0⟩
  let B (i : Fin 3) := ternary.graph (w i) ⟨0,hw 0 i⟩
  let Q := ternary.graph z ⟨0,hz 0⟩
  rw [ternary.eq V (w := u) ⟨0,hu 0⟩,ternary.eq V (w := v) ⟨0,hv 0⟩,
    ← V.multiply _ _ (Signed.product X Y) rfl]
  change ternary.price V z ≤ _
  rw [ternary.eq V ⟨0,hz 0⟩]
  let plus (i j : Fin 3) := i+j
  refine V.quotient (Signed.product X Y) Q B ⟨fun j i => (i,plus i j),?_,?_,?_⟩ ?_
  · change ∀ j k l x y z : Fin 3, C3 x y z ∧ C3 (x+j) (y+k) (z+l) → C3 j k l
    unfold C3
    decide +kernel
  · exact fun _ _ _ _ h => h.1
  · intro j i
    change (u i).toNNReal * (v (plus i j)).toNNReal = (u i * v (plus i j)).toNNReal
    exact (Real.toNNReal_mul (hu i).le).symm
  · intro i
    change ((z i).toNNReal : ℝ) ≤ V.val (B i)
    rw [Real.coe_toNNReal _ (hz i).le]
    exact (ternary.eq V ⟨0,hw 0 i⟩).le

theorem square (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    K V (K V (a*d) (b*e) (c*f)) (K V (a*e) (b*f) (c*d))
      (K V (a*f) (b*d) (c*e)) ≤ K V a b c * K V d e f := by
  refine le_trans (le_of_eq ?_) (project V (u := ![a,b,c]) (v := ![d,e,f])
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption))
  unfold K
  congr 1
  funext j
  fin_cases j <;> change ternary.price V _ = ternary.price V _ <;>
    congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem mixed (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    K V (K V (a*e) (b*d) (c*d)) (K V (a*d) (b*e) (c*d))
      (K V (a*d) (b*d) (c*e)) ≤ K V a b c * K V d d e := by
  have h := square V ha hb hc he hd hd
  rw [← rotate V he hd hd] at h
  have z := rotate V (pos V (mul_pos ha he) (b*d) (c*d))
    (pos V (mul_pos ha hd) (b*d) (c*e)) (pos V (mul_pos ha hd) (b*e) (c*d))
  rw [← z,swap V (pos V (mul_pos ha hd) (b*d) (c*e))
    (pos V (mul_pos ha hd) (b*e) (c*d))] at h
  rwa [← rotate V (pos V (mul_pos ha he) (b*d) (c*d))
    (pos V (mul_pos ha hd) (b*e) (c*d)) (pos V (mul_pos ha hd) (b*d) (c*e))]

end Shannon.Axial.Trit
