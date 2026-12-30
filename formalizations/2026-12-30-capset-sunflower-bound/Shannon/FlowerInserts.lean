module

public import Shannon.FlowerSites

@[expose] public section

/-!
# Inserting restrictions of the ordinary cube

Some layouts use three overlapping restrictions on the six ordinary
positions 3 through 8. A mask in the original restriction maps to the
product of its active letters. Reading in the product then implies the
three pairwise unions of masks are equal.
-/

namespace Shannon.Flower.Wide.Product
open Tensor Region Parity

namespace Insert

def piece : List ℕ → Family
  | [] => .unit
  | k::l => (piece l).cross (.single k 1)

def indicator (l : List ℕ) : Word := fun i => if i ∈ l then 1 else 0

lemma contains {l : List ℕ} (h : l.Nodup) : (piece l).Has (indicator l) := by
  induction l with
  | nil => exact funext fun i => by simp [indicator]
  | cons k l ih =>
    obtain ⟨hk,hl⟩ := List.nodup_cons.mp h
    refine ⟨_,letter k 1,ih hl,rfl,?_,?_⟩
    · intro i
      by_cases e : k = i
      · subst i
        exact .inl (by simp [indicator,hk])
      · exact .inr (by simp [letter,e])
    · funext i
      by_cases e : k = i
      · subst i
        simp [indicator,merge,hk,letter]
      · by_cases hi : i ∈ l <;> simp [indicator,merge,letter,hi,e,Ne.symm e]

def bundle : List ℕ → Family
  | [] => .empty
  | k::l => Gate.overlay (bundle l) (piece k.bitIndices.reverse)

def encode (x : ℕ) : Word := fun i => if x.testBit i then 1 else 0

lemma member {x : ℕ} {l : List ℕ} (h : x ∈ l) : (bundle l).Has (encode x) := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    rw [bundle]
    apply Gate.covers
    rcases List.mem_cons.mp h with rfl|e
    · right
      have j : encode x = indicator x.bitIndices.reverse := by
        funext i
        simp [encode,indicator]
      rw [j]
      exact contains (by simp)
    · exact .inl (ih e)

def slice (n : ℕ) (sizes : List ℕ) :=
  (((List.range (2^n)).filter fun i => i.bitIndices.length ∈ sizes).map (· <<< 3)).reverse

def blocks : Bool → List Family
  | false => []
  | true => [bundle (slice 6 [1,3,6]),bundle (slice 5 [1,3]),bundle (slice 4 [2,4]),
    bundle (slice 6 [2,4])]

def price (b : Book) (use : Bool) (i : ℕ) : Quote :=
  if use then
    match i with
    | 0 => b.point 0
    | 1 => 5*b.point 2
    | 2 => b.point 5
    | 3 => b.point 1
    | _ => .idle
  else .idle

def Link (l r : List ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ l, x <<< d ∈ r ∧ x <<< d < 2^9 ∧ ∀ i ∈ List.range 3, (x <<< d).testBit i = false

instance (l r d) : Decidable (Link l r d) := by unfold Link; infer_instance

variable {q : Shape} {D : Space q} {b : Book} {M : Panel b}

def Ordinary (D : Space q) := ∀ i, 3 ≤ i → i < 9 → q i = .bin ∧ ∀ u, D.mass i u = 1

private lemma binary : ∀ a b c : Bool,
    relation .bin (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) →
    (a || b) = (b || c) ∧ (b || c) = (c || a) := by decide +kernel

lemma pay (e : Ordinary D) {l r : List ℕ} {a : ℝ} {v : Quote} {d : ℕ}
    (p : Mask.Pay M.V Mask.unit l a) (h : Link l r d) (s : M.L v a) :
    Pays M D (bundle r) v := by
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
          exact a (e _ t.1 t.2).1
        simp [m x hx,m y hy,m z hz]
    exact ⟨Nat.eq_of_testBit_eq fun i => by simpa only [Nat.testBit_or] using (per i).1,
      Nat.eq_of_testBit_eq fun i => by simpa only [Nat.testBit_or] using (per i).2⟩
  · intro x hx
    change (∏ j ∈ Finset.range D.size, D.mass j (encode (x <<< d) j)) = 1
    apply Finset.prod_eq_one
    intro i _
    unfold encode
    split
    next g =>
      have b := valid x hx i g
      exact (e _ b.1 b.2).2 _
    · exact D.blank _

set_option maxHeartbeats 5000000 in
theorem paid {p : Plan} {D : Space p.shape} {use : Bool} (h : use = true → Ordinary D)
    (hp : p.blocks = blocks use) (i : ℕ) : Pays M D (p.block i) (price b use i) := by
  rw [Plan.block,hp]
  cases use
  · exact Paid.empty
  specialize h rfl
  match i with
  | 0 =>
    refine pay h (d := 3) (Mask.whole M.V (b := Mask.odd) (by decide))
      (by decide +kernel) ?_
    exact M.p
  | 1 =>
    exact pay h (d := 2) (Mask.five_odd M.V) (by decide +kernel) (M.five.mul M.u)
  | 2 =>
    refine pay h (d := 1) (Mask.whole M.V (b := Mask.four) (by decide))
      (by decide +kernel) ?_
    exact M.pairs
  | 3 =>
    refine pay h (d := 3) (Mask.whole M.V (b := Mask.even) (by decide))
      (by decide +kernel) ?_
    exact M.q
  | _+4 => exact Paid.empty

end Insert
end Shannon.Flower.Wide.Product
