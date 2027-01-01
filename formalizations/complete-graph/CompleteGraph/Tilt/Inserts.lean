module

public import CompleteGraph.Tilt.Sites

@[expose] public section

/-!
# Inserting six-site blocks

The shift keeps the number of active bits. Thus the entire odd block
can use the weighted four-role shell. For the remaining blocks the
minimum numbers of active bits are respectively one, two and two.
-/

namespace Shannon.Complete.Tilt
open Tensor Target Flower Flower.Wide Flower.Stream

open Flower.Wide.Product Flower.Wide.Parity Region
open Product.Insert (Link member bundle encode blocks)

variable {q : Shape} {D : Space q} {b : Book} {M : Frame b}

def Ordinary (M : Frame b) (D : Space q) :=
  9 ≤ D.size ∧ ∀ i, 3 ≤ i → i < 9 → q i = .bin ∧ D.mass i 1 = M.t

def blockPrice (b : Book) (use : Bool) (i : ℕ) :=
  Insert.price b use i * (b.point 7 ^ (if i = 0 then 0 else if i = 1 then 1 else 2 : ℕ))

private theorem shifted (e : Ordinary M D) (x d : ℕ)
    (h : ∀ j, (x <<< d).testBit j → 3 ≤ j ∧ j < 9) :
    D.host.w (encode (x <<< d)) = mass M.t x := by
  let v := x <<< d
  have hs (i : ℕ) : D.mass i (encode v i) = if v.testBit i then M.t else 1 := by
    unfold encode
    split
    next hi => exact (e.2 _ (h i hi).1 (h i hi).2).2
    · exact D.blank i
  have eq : (Finset.range D.size).filter (fun i => v.testBit i) = v.bitIndices.toFinset := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    exact and_iff_right_of_imp (fun a => (h i a).2.trans_le e.1)
  have cnt : v.bitIndices.length = x.bitIndices.length := by
    rw [show v = 2^d*x by rw [mul_comm]; exact Nat.shiftLeft_eq _ _,
      Nat.bitIndices_two_pow_mul,List.length_map]
  change (∏ i ∈ Finset.range D.size, D.mass i (encode v i)) = _
  simp_rw [hs]
  rw [← Finset.prod_filter,eq,Finset.prod_const,List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    cnt,mass]

private lemma binary : ∀ a b c : Bool,
    relation .bin (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) →
    (a || b) = (b || c) ∧ (b || c) = (c || a) := by decide +kernel

lemma pay (e : Ordinary M D) {l r : List ℕ} {a : ℝ} {v : Quote} {d : ℕ}
    (p : Mask.Pay M.V (mass M.t) l a) (h : Link l r d) (s : M.L v a) :
    Witness M D (bundle r) v := by
  have valid (x) (hx : x ∈ l) (j) (hj : (x <<< d).testBit j = true) :
      3 ≤ j ∧ j < 9 := by
    constructor
    · by_contra! g
      exact Bool.false_ne_true ((h x hx).2.2 j (List.mem_range.mpr g) |>.symm.trans hj)
    · by_contra! g
      have z := (h x hx).2.1.trans_le (Nat.pow_le_pow_right (by decide) g)
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt z).symm.trans hj)
  refine ⟨a,.inr (Has.embed p (fun x => encode (x <<< d))
    (fun x hx => member (h x hx).1) ?_ ?_),s⟩
  · intro x y z hx hy hz u
    have per (i : ℕ) : (x.testBit i || y.testBit i) = (y.testBit i || z.testBit i) ∧
        (y.testBit i || z.testBit i) = (z.testBit i || x.testBit i) := by
      have j (x : ℕ) : (x <<< d).testBit (i+d) = x.testBit i := by
        simp [Nat.testBit_shiftLeft]
      by_cases a : q (i+d) = .bin
      · have m := u (i+d)
        simp only [a,encode,j] at m
        exact binary _ _ _ m
      · have m (w) (hw : w ∈ l) : w.testBit i = false := by
          apply Bool.eq_false_iff.mpr
          intro g
          have t := valid w hw _ ((j w).trans g)
          exact a (e.2 _ t.1 t.2).1
        simp [m x hx,m y hy,m z hz]
    exact ⟨Nat.eq_of_testBit_eq fun i => by simpa only [Nat.testBit_or] using (per i).1,
      Nat.eq_of_testBit_eq fun i => by simpa only [Nat.testBit_or] using (per i).2⟩
  · exact fun x hx => shifted e x d (valid x hx)

set_option maxHeartbeats 10000000 in
theorem blocks_ok {p : Plan} {D : Space p.shape} {use : Bool} (h : use = true → Ordinary M D)
    (hp : p.blocks = blocks use) (i : ℕ) :
    Witness M D (p.block i) (blockPrice b use i) := by
  rw [Plan.block,hp]
  cases use
  · exact Witness.empty
  specialize h rfl
  match i with
  | 0 =>
    apply pay h (d := 3) (odd M.V M.tpos) (by decide +kernel)
    exact (M.p.mul (M.mark.pow 0)).mono (by rw [pow_zero,mul_one])
  | 1 =>
    refine pay h (d := 2) (layer (Mask.five_odd M.V) M.low 1 (by decide +kernel))
      (by decide +kernel) ?_
    exact ((M.five.mul M.u).mul (M.mark.pow 1)).mono (mul_comm _ _).le
  | 2 =>
    refine pay h (d := 1) (layer (Mask.whole M.V (b := Mask.four) (by decide))
      M.low 2 (by decide +kernel)) (by decide +kernel) ?_
    exact (M.pairs.mul (M.mark.pow 2)).mono (mul_comm _ _).le
  | 3 =>
    refine pay h (d := 3) (layer (Mask.whole M.V (b := Mask.even) (by decide))
      M.low 2 (by decide +kernel)) (by decide +kernel) ?_
    exact (M.q.mul (M.mark.pow 2)).mono (mul_comm _ _).le
  | _+4 => exact Witness.empty

end Shannon.Complete.Tilt
