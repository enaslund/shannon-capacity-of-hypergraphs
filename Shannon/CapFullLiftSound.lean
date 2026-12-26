module

public import Shannon.CapFullLift

@[expose] public section

/-!
# Evaluation of the selector formulas

Eliminating the tape gives exactly the unreduced expressions in
`CapFullDef`. This calculation takes place in ordinary units.
-/
noncomputable section
namespace Shannon.CapFull.Lift
open Tensor (Global)
open Target (cap S)
open Term
variable (V : Global cap) (k : ℝ) (r : Tape)

private lemma half_eq (i : ℕ) (z : Term) (σ : Fin 5 → ℝ) :
    (half i z).eval V σ = P V (z.eval V σ) := by
  norm_num [half,scaled,eval,P]
  ring

private lemma zero_eq (x y u v : ℝ) :
    (zero r).eval V ![k,x,y,u,v] = L0 V k := by
  norm_num [zero,square,scaled,plus,eval,L0]
  ring

private lemma point_eq (j : ℕ) (z : Term) (x y u v : ℝ) :
    (point r j z).eval V ![k,x,y,u,v] = L V k (z.eval V ![k,x,y,u,v]) := by
  simp only [point,square,scaled,plus,eval,L]
  norm_num
  rw [← mul_assoc]
  ring

private lemma first_eq (j : ℕ) (z : Term) (x y u v : ℝ) :
    (first r j z).eval V ![k,x,y,u,v] = P V (P V (P V (L V k (z.eval V ![k,x,y,u,v])))) := by
  simp only [first,half_eq,point_eq]

theorem height_eq (x y u v : ℝ) :
    (height r).eval V ![k,x,y,u,v] = H V k := by
  simp only [height,plus,scaled,eval,half_eq,zero_eq,H]
  norm_num
  ring

theorem select_eq (x y u v : ℝ) :
    (select r).eval V ![k,x,y,u,v] = I V k := by
  simp only [select,scaled,eval,half_eq,zero_eq,I,eps]
  norm_num
  ring

theorem armT_eq (u v : ℝ) :
    (armT r).eval V ![k,M V k,i V k,u,v] = T V k := by
  simp only [armT,plus,scaled,eval,first_eq,T,v1,R1,eps,f1]
  norm_num [p1,P1,eps]
  ring_nf

private lemma second_eq (y u v : ℝ) :
    (second r).eval V ![k,t V k,y,u,v] = f2 V k := by
  norm_num [second,plus,scaled,eval,p1,P1,eps,f2]
  ring

private lemma third_eq (y u v : ℝ) :
    (third r).eval V ![k,s V k,y,u,v] = f3 V k := by
  norm_num [third,plus,scaled,eval,p2,P2,f3]
  ring

private lemma repeat2_eq (j : ℕ) (z : Term) (x u v : ℝ) :
    (repeatPoint r j (1/512) (1/64) z).eval V ![k,x,a V k,u,v] =
      R2 V k (z.eval V ![k,x,a V k,u,v]) := by
  simp only [repeatPoint,plus,scaled,eval,point_eq,R2]
  norm_num
  ring

private lemma repeat3_eq (j : ℕ) (z : Term) (x u v : ℝ) :
    (repeatPoint r j (7/12288) (1/512) z).eval V ![k,x,b V k,u,v] =
      R3 V k (z.eval V ![k,x,b V k,u,v]) := by
  simp only [repeatPoint,plus,scaled,eval,point_eq,R3]
  norm_num
  ring

theorem armW_eq (u v : ℝ) :
    (armW r).eval V ![k,t V k,a V k,u,v] = W V k := by
  simp only [armW,plus,scaled,eval,repeat2_eq,second_eq,W,v2]
  norm_num [p2,P2]
  ring

theorem armB_eq (y u v : ℝ) :
    (armB r).eval V ![k,t V k,y,u,v] = B V k := by
  simp only [armB,scaled,eval,second_eq,B]
  norm_num

theorem armC_eq (u v : ℝ) :
    (armC r).eval V ![k,s V k,b V k,u,v] = C V k := by
  simp only [armC,plus,scaled,eval,repeat3_eq,third_eq,C,v3]
  norm_num [p3,P3]
  ring

theorem armD_eq (y u v : ℝ) :
    (armD r).eval V ![k,c V k,y,u,v] = D V k := by
  norm_num [armD,plus,scaled,eval,p3,P3,D,f4]
  ring

theorem higher_eq (j : ℕ) (hj : 6 ≤ j ∧ j ≤ 9) (x y u v : ℝ) :
    (higher r j).eval V ![k,x,y,u,v] = extend j x := by
  obtain ⟨_,_⟩ := hj
  interval_cases j <;> norm_num [higher,plus,scaled,eval,extend]

end Shannon.CapFull.Lift
