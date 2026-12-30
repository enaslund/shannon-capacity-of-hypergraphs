module

public import Shannon.FlowerGeomFour

@[expose] public section

/-!
# Two finer tags for the corner construction

The three nonempty masks of a binary square are crossed with the
four-corner alphabet and two normalized binary positions. On each
of the two singleton masks one of these positions separates three
cells into two layers. We price the resulting 36 cells in seven steps.
-/

noncomputable section
namespace Shannon.Flower.Mask.Corner
open Tensor Target Region Adm.Partition
open Adm.Partition.Tree (leaf pair)

private def address (n : ℕ) :=
  (((Fin.ofNat 3 (n/16),Fin.ofNat 4 (n/4)),Fin.ofNat 2 (n/2)),Fin.ofNat 2 n)

private def sum := pair false 0
private def ord := pair true 0
private def atom (i j f g : ℕ) := leaf (16*i+4*j+2*f+g)
private def left (j f : ℕ) := ord (atom 1 j f 0) (atom 1 j f 1)
private def right (j g : ℕ) := ord (atom 2 j 0 g) (atom 2 j 1 g)

private def full (j : ℕ) :=
  ord (ord (atom 0 j 0 0) (atom 0 j 0 1)) (ord (atom 0 j 1 0) (atom 0 j 1 1))

private def staircase :=
  let r := ord (full 2) (full 1)
  let r := ord r (sum (left 3 0) (full 0))
  let r := ord r (sum (sum (left 0 0) (left 1 0)) (right 3 0))
  let r := ord r (sum (sum (left 3 1) (right 0 0)) (right 1 0))
  let r := ord r (sum (sum (left 0 1) (left 1 1)) (right 3 1))
  ord r (sum (right 0 1) (right 1 1))

local instance binary (i j k) : Decidable (S2 i j k) := by unfold S2; infer_instance

variable {T : Graph} (V : Global T) {t w a b c d x y u v : ℝ}

def stairs (t w a b c d x y u v : ℝ) :=
  let r := S V (t*w*c) (t*w*b)
  let r := S V r (t*d*x+t*w*a)
  let r := S V r (t*a*x+t*b*x+w*d*u)
  let r := S V r (t*d*y+w*a*u+w*b*u)
  let r := S V r (t*a*y+t*b*y+w*d*v)
  S V r (w*a*v+w*b*v)

private theorem check :
    staircase.check (fun i => [address i])
      (together (together (together shape.H Adm.evenRel) S2) S2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem beam_stairs (ht : 0 < t) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hk : Adm.K V a b c d = 1) (hf : S V x y = 1) (hg : S V u v = 1) :
    Pay V (tagged t w 1) beam (stairs V t w a b c d x y u v) := by
  have p : Nonneg ![t*w,t,w] := by intro i; fin_cases i <;> simp <;> positivity
  have q : Nonneg ![a,b,c,d] := by intro i; fin_cases i <;> simp <;> positivity
  have l : Nonneg ![x,y] := by intro i; fin_cases i <;> simp <;> positivity
  have r : Nonneg ![u,v] := by intro i; fin_cases i <;> simp <;> positivity
  have h := (((AdmVal.Budget.model V shape p).pair (AdmVal.Budget.model V Adm.evenModel q)).pair
    (AdmVal.Budget.model V ordered l)).pair (AdmVal.Budget.model V ordered r)
  have z := h.tree address (R := together (together (together shape.H Adm.evenRel) S2) S2) (fun _ _ _ e => e) check
  simp only [staircase,ord,sum,full,left,right,atom,Adm.Partition.Tree.run,exactPrices,
    ↓reduceIte] at z
  norm_num [cross,ground,address,Fin.ofNat] at z
  have f {m : ℝ} (hm : 0 ≤ m) : S V (m*x) (m*y) = m := by rw [S_mul V hm,hf,mul_one]
  have g {m : ℝ} (hm : 0 ≤ m) : S V (m*u) (m*v) = m := by rw [S_mul V hm,hg,mul_one]
  have k {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) : S V (m*x*r) (m*y*r) = m*r := by
    rw [mul_right_comm m x,mul_right_comm m y,f (mul_nonneg hm hr)]
  change _ ≤ _ * Adm.K V a b c d * S V x y * S V u v at z
  rw [hk,hf,hg,mul_one,mul_one,mul_one] at z
  simp (disch := positivity) only [g,k,f] at z
  refine (price V ht hw).lower ?_ z
  have o {i j : ℝ} (hi : 0 < i) : 0 < S V i j := hi.trans_le (ordered.lower V ![i,j] 0)
  unfold stairs
  repeat apply o
  positivity

end Shannon.Flower.Mask.Corner
