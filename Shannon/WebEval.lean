module

public import Shannon.WebBox

@[expose] public section

/-!
# Interpreting the early selectors in ordinary units
-/
noncomputable section
namespace Shannon.Web.Model
open Tensor (Global)
open Target (cap S)
open CapFull (Term P P1 P2 P3 eps)
open CapFull.Term (eval)
open CapFull.Lift (half scaled square plus second third p1 p2 p3 Tape)
open Selector

variable (V : Global cap) (k : ℝ)

def L0 := Real.sqrt (S V (S V 16 12) (tip V)) / 8

def L (z : ℝ) :=
  let w := S V 1 z
  let u := k*w
  Real.sqrt (S V (S V 16 (8+4*w)) (8 + (u + 0.499/8*(u*u)))) / 8

def f1 := M V k / 96
def R1 (z : ℝ) := (1-eps)/96*i V k + eps/8*P V (P V (P V (L V k z)))
def v1 := R1 V k (R1 V k (f1 V k))
def f2 := P1*t V k/384 + (1-P1)/32
def R2 (z : ℝ) := a V k / 512 + L V k z / 64
def v2 := R2 V k (R2 V k (f2 V k))
def f3 := P2*s V k/1536 + (1-P2)/128
def R3 (z : ℝ) := 7*b V k / 12288 + L V k z / 512
def v3 := R3 V k (R3 V k (f3 V k))
def f4 := P3*c V k/6144 + (1-P3)/512
def R4 (z : ℝ) := 15*o V k / 98304 + L V k z / 4096
def v4 := R4 V k (R4 V k (f4 V k))
def P4 : ℝ := 1-1/32+3/32^2-2/32^3

private lemma half_eq (n : ℕ) (z : Term) (σ : Fin 5 → ℝ) :
    (half n z).eval V σ = P V (z.eval V σ) := by
  norm_num [half,scaled,eval,P]
  ring

private lemma initial_eq (r : Tape) (x y u v : ℝ) :
    (initial r).eval V ![x,tip V,y,u,v] = L0 V := by
  norm_num [initial,square,scaled,eval,L0]
  ring

private lemma point_eq (r : Tape) (j : ℕ) (z : Term) (x y u v : ℝ) :
    (point r j z).eval V ![k,x,y,u,v] = L V k (z.eval V ![k,x,y,u,v]) := by
  norm_num [point,square,scaled,plus,eval,L]
  ring

private lemma first_eq (r : Tape) (j : ℕ) (z : Term) (x y u v : ℝ) :
    (first r j z).eval V ![k,x,y,u,v] =
      P V (P V (P V (L V k (z.eval V ![k,x,y,u,v])))) := by
  simp only [first,half_eq,point_eq]

private lemma twice_eq (r : Tape) (α β : ℚ) (z : Term) (x y u v : ℝ) :
    (twice r α β z).eval V ![k,x,y,u,v] =
    let F := fun z => ((if 0 < α then (α:ℝ) else 1)*y +
      (if 0 < β then (β:ℝ) else 1)*L V k z)
    F (F (z.eval V ![k,x,y,u,v])) := by
  simp only [twice,plus,scaled,eval,point_eq]
  rfl

private lemma second_eq (r : Tape) (y u v : ℝ) :
    (second r).eval V ![k,t V k,y,u,v] = f2 V k := by
  norm_num [second,plus,scaled,eval,p1,P1,eps,f2]
  ring

private lemma third_eq (r : Tape) (y u v : ℝ) :
    (third r).eval V ![k,s V k,y,u,v] = f3 V k := by
  norm_num [third,plus,scaled,eval,p2,P2,f3]
  ring

private lemma unlog_pos {x : ℝ} (h : 0 < x) : unlog (rightBound x) = x := by
  rw [unlog,rightBound,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',Real.exp_log h]

private lemma recover_pair (x : ℝ) : unlog (rightBound (pair V x)) = pair V x :=
  unlog_pos ((by norm_num : (0:ℝ) < 12).trans_le (Target.signed.lower V ![12,x,x] 0))

private lemma recover_tip : unlog (rightBound (tip V)) = tip V :=
  unlog_pos (zero_lt_one.trans_le (Target.ordered.lower V ![Target.K V 4 4 2,1] 1))

variable {V k} (hk : k ∈ Set.Icc (0.096354:ℝ) 0.25)
include hk

private lemma recover_k : unlog (rightBound k) = k := unlog_pos (by linarith [hk.1])

theorem H_eq : H V k = (24 + 12*P V (P V (P V (P V (L0 V))))) / (1-1/128) := by
  rw [H,selectPrice,recover_tip,recover_k hk]
  simp only [program,height,plus,scaled,eval,half_eq,initial_eq]
  norm_num
  ring

theorem I_eq : I V k =
    (24 + 12*L0 V + 12*eps*P V (P V (L0 V)) + 3*eps*(k+0.499*k^2/68)) / (1-eps) := by
  rw [I,selectPrice,recover_tip,recover_k hk]
  simp only [program,select,scaled,eval,half_eq,initial_eq,eps]
  norm_num
  ring

theorem T_eq : T V k = 3*(M V k + 12*v1 V k) / P1 := by
  have hm : 0 < M V k := lt_of_lt_of_le (by norm_num) (M_box (V := V) hk).2.1
  rw [T,selectPrice,recover_k hk,unlog_pos hm,i,recover_pair]
  simp only [program,armT,plus,scaled,eval,first_eq,v1,R1,eps,f1,i]
  norm_num [p1,P1,eps]
  ring_nf

theorem W_eq : W V k = 1344*(f2 V k + v2 V k/16) / P2 := by
  rw [W,selectPrice,recover_k hk,t,a,recover_pair,recover_pair,← t,← a]
  simp only [program,armW,plus,scaled,eval,twice_eq,second_eq,v2,R2]
  norm_num [p2,P2]
  ring_nf

theorem B_eq : B V k = 1632*f2 V k := by
  rw [B,selectPrice,recover_k hk,t,recover_pair,← t]
  simp only [program,CapFull.Lift.armB,scaled,eval,second_eq]
  norm_num

theorem C_eq : C V k = 5760*(f3 V k + v3 V k/32) / P3 := by
  rw [C,selectPrice,recover_k hk,s,b,recover_pair,recover_pair,← s,← b]
  simp only [program,armC,plus,scaled,eval,twice_eq,third_eq,v3,R3]
  norm_num [p3,P3]
  ring_nf

theorem O_eq : O V k = 6336*f3 V k := by
  rw [O,selectPrice,recover_k hk,s,recover_pair,← s]
  simp only [program,scaled,eval,third_eq]
  norm_num

theorem D_eq : D V k = (24*32*31/P4)*(f4 V k + v4 V k/64) := by
  rw [D,selectPrice,recover_k hk,c,o,recover_pair,recover_pair,← c,← o]
  simp only [program,armD,plus,scaled,eval,twice_eq,f4,v4,R4]
  norm_num [p3,P3,P4,p₄,f4]
  ring_nf

end Shannon.Web.Model
