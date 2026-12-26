module

public import Shannon.Cube

@[expose] public section

/-!
# Signed products with arbitrary placements of the center

A bit records the presence of a cell, indexed by its initial role and
zero positions. A new binary position doubles one block. The other block
may include a center at that position if the two old supports are disjoint.
We only require upper bounds on supports, so no injectivity lemma for the
bit indices is needed.
-/
namespace Shannon.Weave
open Tensor (Global Graph)
open Schedule Schedule.Base Region Orders

def offset (j : ℕ) := 4 * 2^j

def index (x : Orders.Cell ℕ) := x.1.val + ∑ j ∈ x.2, offset j

def extend (j L R : ℕ) (put : Bool) :=
  ((L <<< offset j) ||| R) ||| (if put then 2^(offset j) else 0)

variable {α : Type} {T : Graph} {V : Global T} {B : Base α} {v : ℕ → ℝ}
    {J : Finset ℕ} {j L R : ℕ} {a b : ℝ}

def inside (B : Base α) (J : Finset ℕ) (L : ℕ) (x : Raw α) : Prop :=
  inSet J x ∧ B.cell x ≠ centre ∧ L.testBit (index (B.cell x)) = true

private lemma raised (hj : j ∉ J) {x : Raw α} (h : inSet J x) :
    index (B.cell (setZero j x)) = offset j + index (B.cell x) := by
  have e : j ∉ x.2 := fun m => hj (h m)
  simp [index,cell,setZero,e,add_left_comm]

private lemma zero_side (_hj : j ∉ J) {x : Raw α} (h : inSet J x) :
    inSet (insert j J) (setZero j x) ∧ B.cell (setZero j x) ≠ centre := by
  exact ⟨Finset.insert_subset_insert _ h, by simp [cell,setZero,centre]⟩

private lemma left {p : Bool} (hj : j ∉ J) {x : Raw α} (h : inside B J L x) :
    inside B (insert j J) (extend j L R p) (setZero j x) := by
  have hz := zero_side (B := B) hj h.1
  refine ⟨hz.1,hz.2,?_⟩
  simp [extend,raised hj h.1,Nat.testBit_or,Nat.testBit_shiftLeft,h.2.2]

private lemma right {p : Bool} {x : Raw α} (h : inside B J R x) :
    inside B (insert j J) (extend j L R p) x := by
  refine ⟨Finset.Subset.trans h.1 (Finset.subset_insert _ _),h.2.1,?_⟩
  simp [extend,Nat.testBit_or,h.2.2]

private lemma shift (hj : j ∉ J) (hv : 0 < v j)
    (A : Has V (B.host v) (inside B J L) a) {p : Raw α → Prop}
    (mem : ∀ x, inside B J L x → p (setZero j x)) :
    Has V (B.host v) p (v j*a) := by
  apply Has.scaled A hv (setZero j) mem
  · intro x y z hx hy hz he
    refine ⟨he.1,?_⟩
    have h := physical_drop j (physical_of he)
    rw [erase_zero hj hx.1, erase_zero hj hy.1, erase_zero hj hz.1] at h
    exact h.2
  · intro x hx
    have h : j ∉ x.2 := fun m => hj (hx.1 m)
    simp [host,setZero,Finset.prod_insert h,mul_assoc]

theorem plain (hj : j ∉ J) (hv : 0 < v j)
    (A : Has V (B.host v) (inside B J L) a) (C : Has V (B.host v) (inside B J R) b) :
    Has V (B.host v) (inside B (insert j J) (extend j L R false)) (Binary.S V (v j*a) b) := by
  let q := inside B (insert j J) (extend j L R false)
  have h : Has V (B.host v) (fun x => q x ∧ digit j (B.cell x) = 0) (v j*a) :=
    shift hj hv A (fun _ hx => ⟨left hj hx,by simp [digit,cell,setZero]⟩)
  have r : Has V (B.host v) (fun x => q x ∧ digit j (B.cell x) = 1) b := by
    apply C.weaken
    intro x hx
    have hn : j ∉ x.2 := fun m => hj (hx.1 m)
    exact ⟨right hx,by simp [digit,cell,hn]⟩
  let P := fun i : Fin 2 => fun x => q x ∧ digit j (B.cell x) = i
  have mem (i : Fin 2) (x : Raw α) (hx : ![P 0,P 1] i x) : digit j (B.cell x) = i := by
    fin_cases i <;> exact hx.2
  apply Region.pair (s := true) h r (fun _ hx => hx.1) (fun _ hx => hx.1)
  intro i k m x y z hx hy hz he
  change S2 i k m
  rw [← mem i x hx,← mem k y hy,← mem m z hz]
  exact he.2 j

/-- Classify residual cells by membership in the doubled branch. -/
private def color (L : ℕ) (x : Orders.Cell ℕ) : Fin 4 :=
  if x = centre then 0 else if L.testBit (index x) then 2 else 1

private def branch (B : Base α) (L j : ℕ) (x : Raw α) :=
  step false (color L (drop j (B.cell x)),digit j (B.cell x))

private lemma reads_branch : Reads (B.host v) (branch B L j) := by
  intro x y z h
  apply step_check
  · simp
  · have h0 (q : Orders.Cell ℕ) (a : color L q = 0) : q = centre := by
      by_contra hn
      unfold color at a
      rw [ite_eq_right hn] at a
      split at a <;> contradiction
    have e := physical_drop j (physical_of h)
    exact ⟨fun t => congrArg (color L) (centred _ _ _ (h0 _ t) e),
      fun t => congrArg (color L) (centred _ _ _ (h0 _ t) (rotate e)),
      fun t => congrArg (color L) (centred _ _ _ (h0 _ t) (rotate (rotate e)))⟩
  · exact h.2 j

theorem withCenter (hj : j ∉ J) (hv : 0 < v j) (dis : L &&& R = 0)
    (A : Has V (B.host v) (inside B J L) a) (C : Has V (B.host v) (inside B J R) b)
    (i : α) (hi : 0 < B.w i) (h0 : B.role i = 0) :
    Has V (B.host v) (inside B (insert j J) (extend j L R true))
      (Binary.S V (v j*a) (v j*B.w i+b)) := by
  let q := inside B (insert j J) (extend j L R true)
  have l : Has V (B.host v) (Part q (branch B L j) 1 0) (v j*a) := by
    apply shift hj hv A
    intro x hx
    refine ⟨left hj hx,?_⟩
    have hd : digit j (B.cell (setZero j x)) = 0 := by simp [digit,cell,setZero]
    unfold branch
    rw [hd,erase_zero hj hx.1,color,ite_eq_right hx.2.1,ite_eq_left hx.2.2]
    rfl
  have r : Has V (B.host v) (Part q (branch B L j) 1 2) b := by
    apply C.weaken
    intro x hx
    have hn : j ∉ x.2 := fun m => hj (hx.1 m)
    have nd : ¬ L.testBit (index (B.cell x)) = true := by
      intro h
      have t : (L &&& R).testBit (index (B.cell x)) = true := by
        rw [Nat.testBit_and,h,hx.2.2]; rfl
      simp [dis] at t
    have hd : drop j (B.cell x) = B.cell x := by simp [drop,cell,hn]
    have ho : digit j (B.cell x) = 1 := by simp [digit,cell,hn]
    refine ⟨right hx,?_⟩
    unfold branch
    rw [hd,ho,color,ite_eq_right hx.2.1,ite_eq_right nd]
    rfl
  have m : Has V (B.host v) (Part q (branch B L j) 1 1) (v j*B.w i) := by
    apply Region.point (x := (i,{j})) _ (mul_pos hv hi) (by simp [host])
    constructor
    · refine ⟨Finset.singleton_subset_iff.mpr (by simp), by simp [cell,centre], ?_⟩
      simp [extend,Nat.testBit_or,index,cell,h0]
    · have hd : drop j (B.cell (i,{j})) = centre := by simp [drop,cell,h0,centre]
      have hz : digit j (B.cell (i,{j})) = 0 := by simp [digit,cell]
      unfold branch
      rw [hd,hz,color,ite_eq_left rfl]
      rfl
  exact (join reads_branch l (independent_sum reads_branch m r)).weaken (fun _ hx => hx.1)

open scoped NNReal in
theorem bound [Fintype α] [Nonempty α] (hv : ∀ j, 0 < v j) (hw : ∀ i, 0 < B.w i)
    (A : Has V (B.host v) (inside B J L) a) :
    a ≤ (∏ j ∈ J, Binary.s V (v j)) * B.M.price V B.w := by
  obtain ⟨G,hG,f,hr,hm⟩ := cube V v hv J
  have hex : ∃ i, 0 < B.w i := ⟨Classical.arbitrary α,hw _⟩
  let X := B.M.graph B.w hex
  let g : Raw α → (Signed.product G X).val.Letter := fun x => (f x.2,x.1)
  rw [← hG,B.M.eq V hex,← V.multiply G X (Signed.product G X) rfl]
  apply A.bound _ g
  · exact fun _ _ _ hx hy hz he => ⟨he.2,hr _ _ _ hx.1 hy.1 hz.1 he.1⟩
  · intro x hx
    change ((G.val.mass (f x.2) * (B.w x.1).toNNReal : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul,hm _ hx.1,Real.coe_toNNReal _ (hw _).le]
    rfl

end Shannon.Weave
