module

public import Shannon.SunShell
public import Shannon.SignedOrders
public import Shannon.Alternative

@[expose] public section

/-!
# Products for the sunflower bound

The six-position quotient has two arms. Use the subset program on its
four-role arm. Only one reserved position is needed, so both reserved
slots receive the same weight. Close that arm, divide by the costs of
the positions used, and apply one more signed step to the outer quotient.
-/

namespace Shannon.Flower
open Tensor Target Tangent Axial Schedule

structure Product where
  low : List ℕ
  x : ℕ
  z : ℕ
  u : ℕ
  first : ℕ
  mark : ℕ
  program : List ℕ
  close : ℕ
  inside : ℕ
  left : ℕ
  outside : ℕ

variable (s : List ℕ) (b : Book) (f : Product)

def index : ℕ → ℕ
  | 0 | 1 => f.x
  | j+2 => f.low[j]?.getD 0

/-- 255 denotes a position of weight one, charged at the target capacity. -/
def factor (j : ℕ) := if index f j = 255 then N 1 else ratio b (index f j)
def rebate (j : ℕ) :=
  if index f j = 255 then Price.inverse (ref b) 3 else Y b (index f j)

def job : Chains.Job :=
  let t := factor b f
  let line := Grid.support s b
  let start := line f.mark (N 1 + t 0 * N 10) (N 10)
  ⟨s,f.low.length,t,N 6,⟨line f.first (N 1) (N 10), N 10, start, start⟩,
    fun j l => line l (N 1 + t j * N 10) (t j * N 6 + N 10)⟩

def discount : ℕ → Price
  | 0 => N 1
  | j+1 => discount j * rebate b f (j+2)

def inner (a : Chains.Arms) :=
  let x := factor b f 0
  let h := Grid.support s b f.close (x * a.g) (a.h + x * N 6)
  Grid.extend s b f.z f.inside (N 6) a.r h * rebate b f 0 * discount b f f.low.length

def price :=
  let w := Chains.run b (job s b f) f.program
  if w.mask = 2^f.low.length-1 then
    let left := Grid.support s b f.left (N 6) (N 9)
    Grid.extend s b f.u f.outside (N 1) left (inner s b f w.arms) * Price.inverse (ref b) 3 ^ 6
  else N 1

noncomputable section

structure Quotes extends Panel (Binary.sun 1) s where
  capacity_eq : aux 3 = capacity S2

namespace Quotes
variable {s} (M : Quotes s)

lemma gamma : M.Valid b (Price.direct (ref b) 3) (capacity S2) := by
  rw [← M.capacity_eq]
  exact M.direct b 3

lemma gammaInv : M.Valid b (Price.inverse (ref b) 3) (capacity S2)⁻¹ := by
  rw [← M.capacity_eq]
  exact M.inverse b 3

lemma six : M.Valid b (N 6) 6 := by simpa using M.num b (by decide : 0 < 6)
lemma ten : M.Valid b (N 10) 10 := by simpa using M.num b (by decide : 0 < 10)

def v (j : ℕ) := if index f j = 255 then (1:ℝ) else (M.t (index f j)).v

lemma ratio_valid (j : ℕ) : M.Valid b (factor b f j) (M.v f j) := by
  unfold factor v
  split
  · exact M.one b
  · exact M.vratio b _

lemma refund (j : ℕ) :
    M.Valid b (rebate b f j) (Binary.s M.V (M.v f j))⁻¹ := by
  unfold rebate v
  split
  · rw [Binary.exact_sunflower]; exact M.gammaInv b
  · rw [Contact.bill,one_div,inv_inv]; exact M.y b _

def cost (n : ℕ) := ∏ j ∈ Finset.range n, Binary.s M.V (M.v f (j+2))

lemma refund_all (n : ℕ) : M.Valid b (discount b f n) (M.cost f n)⁻¹ := by
  induction n with
  | zero => simpa [cost,discount] using M.one b
  | succ n ih =>
    rw [cost,Finset.prod_range_succ,mul_inv]
    exact ih.mul (M.refund b f (n+2))

def input : Chains.Input (Fin 4) b (job s b f) M.toPanel where
  base := marked 6 1 10
  weight := M.v f
  z := 6
  center := M.six b
  factor := M.ratio_valid b f
  center_arm J := Base.empty_role 0 (by norm_num [marked]) J none

lemma starts : (M.input b f).Starts := by
  let D := M.input b f
  have h₀ := M.six b
  have h₁ := M.one b
  have hd := M.ten b
  have base := shell_start M.V D.weight D.positive h₀.pos h₁.pos hd.pos
  have first := h₁.support hd f.first
  rw [ordered_value _ _ _ hd.pos] at first
  have start := (h₁.add ((D.factor 0).mul hd)).support hd f.mark
  rw [ordered_value _ _ _ hd.pos] at start
  refine ⟨⟨⟨_,(base 0).1,first⟩,?_,?_,?_⟩,?_⟩
  · exact ⟨_,Base.empty_role (B := D.base) 3 hd.pos _ _,hd⟩
  · exact ⟨_,(base 0).2.2,start⟩
  · exact ⟨_,(base 1).2.2,start⟩
  · intro j l
    have r := D.factor j
    have y := (r.mul h₀).add hd
    have line := (h₁.add (r.mul hd)).support y l
    rw [ordered_value _ _ _ y.pos] at line
    exact ⟨_,(base j).2.1,line⟩

private lemma inner_valid (a : Chains.Arms)
    (h : (M.input b f).Good (Chains.lowSet f.low.length (2^f.low.length-1)) a) :
    M.Valid b (inner s b f a) (shellCost M.V 6 1 10) := by
  let D := M.input b f
  have hx := Chains.fresh (by decide : 0 < 2) f.low.length (2^f.low.length-1)
  obtain ⟨g,hg,vg⟩ := h.r
  obtain ⟨k,hk,vk⟩ := h.g.sum (by decide) (h.h.marked hx) hx rfl f.close
  have hw (i) : 0 < D.base.w i := by
    fin_cases i <;> norm_num [D,input,marked]
  have p := Base.close_arm D.positive hw (Base.empty_role 0 (hw 0) _ _) hg hk
  rw [Finset.prod_insert hx,Chains.full,
    Finset.prod_image (by intro i _ j _ e; exact Nat.add_right_cancel e)] at p
  change signedCost M.V 6 g k ≤ Binary.s M.V (M.v f 0) * M.cost f f.low.length *
    shellCost M.V 6 1 10 at p
  have q' := (M.six b).extend vg vk f.z f.inside
  have a' := M.refund b f 0
  have b' := M.refund_all b f f.low.length
  apply (((q'.mono p).mul a').mul b').mono
  have hc := inv_pos.mp b'.pos
  have hx' := inv_pos.mp a'.pos
  exact le_of_eq (by field_simp)

theorem valid : M.Valid b (price s b f) 1 := by
  simp only [price]
  split
  next he =>
    have h := (M.starts b f).program_ok f.program
    change (M.input b f).Good (Chains.lowSet f.low.length _) _ at h
    rw [he] at h
    have i := M.inner_valid b f _ h
    have nine : M.Valid b (N 9) 9 := by simpa using M.num b (by decide : 0 < 9)
    have l := (M.six b).support nine f.left
    have q' := (M.one b).extend l i f.u f.outside
    have p := shell_bound M.V
    rw [Binary.exact_sunflower] at p
    apply ((q'.mono p).mul ((M.gammaInv b).pow 6)).mono
    rw [← mul_pow,mul_inv_cancel₀ (M.gamma b).pos.ne',one_pow]
  next => exact M.one b

end Quotes
end
end Shannon.Flower
