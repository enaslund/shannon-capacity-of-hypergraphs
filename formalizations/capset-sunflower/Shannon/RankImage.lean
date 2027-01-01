module

public import Shannon.RankTable

@[expose] public section

/-!
# Reading the seven-dimensional selection table

Encode a vector as an integer between 0 and 127. Addition becomes
bitwise XOR. The row symmetries give invariance under a change of
basis. The mask tests exclude the two types of forbidden flag triples.
Finally, summing the numbers of set bits gives the exact probability
of accepting three independent uniform samples.
-/

namespace Shannon.Layer.Active.Selection.Seven
open Tensor Target Flags Projective
open scoped Classical BigOperators

abbrev Vector := F × F × F × F × F × F × F

def encode (u : Vector) : ℕ :=
  let (a, b, c, d, e, f, g) := u
  a.val + 2 * b.val + 4 * c.val + 8 * d.val + 16 * e.val + 32 * f.val + 64 * g.val

private theorem small : ∀ u : Vector, encode u < 128 := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem xor : ∀ u v : Vector, encode (u + v) = encode u ^^^ encode v := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private noncomputable def code : Vector ≃ Fin 128 :=
  Equiv.ofBijective (fun u => ⟨encode u, small u⟩) (by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, by decide +kernel⟩
    intro i
    obtain ⟨x, hx⟩ := (show ∀ i : Fin 128, ∃ x : Vector, encode x = i.val by decide +kernel) i
    exact ⟨x, Fin.ext hx⟩)

private lemma at_index {f : ℕ → Bool} {i n : ℕ} (h : every f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | a
    · exact h.1
    · exact ih h.2 a

/-- Translating by the b-th basis vector toggles bit b of a vector index. -/
private lemma exchange_bit (m i b : ℕ) (hi : i < 128) (hb : b < 7) :
    (exchange m (1 <<< b)).testBit i = m.testBit (i ^^^ (1 <<< b)) ∧
      i ^^^ (1 <<< b) < 128 := by
  have h : ∀ j : Fin 128, ∀ a : Fin 7,
      let x := j.val
      let d := 1 <<< a.val
      x ^^^ d < 128 ∧
        (((low d).testBit x ∧ d + x = x ^^^ d ∧
            ¬(decide (x ≥ d) && (low d).testBit (x - d)) = true) ∨
          (¬(low d).testBit x ∧ x ≥ d ∧ (low d).testBit (x - d) ∧ x - d = x ^^^ d)) := by
    decide +kernel
  obtain ⟨hs, h'⟩ := h ⟨i, hi⟩ ⟨b, hb⟩
  refine ⟨?_, hs⟩
  simp only [exchange, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  dsimp only at h'
  rcases h' with ⟨q, e, z⟩ | ⟨q, g, u, e⟩
  · simp [q, e]
    exact fun g _ u => (z (by simp [g, u])).elim
  · rw [u]
    simp [q, g, e]

private lemma permute_bit (m x i n : ℕ) (hx : x < 128) (hi : i < 128) (hn : n ≤ 7) :
    (permute m x n).testBit i = m.testBit (i ^^^ (x % 2 ^ n)) := by
  induction n generalizing i with
  | zero => simp [permute, Nat.mod_one]
  | succ b ih =>
    have e : ∀ t : Fin 128, ∀ a : Fin 7, t.val % 2 ^ (a.val + 1) =
        (if t.val.testBit a.val then 1 <<< a.val else 0) ^^^ (t.val % 2 ^ a.val) := by
      decide +kernel
    have h := e ⟨x, hx⟩ ⟨b, hn⟩
    dsimp only at h
    rw [permute, h]
    split
    · obtain ⟨u, v⟩ := exchange_bit (permute m x b) i b hi hn
      rw [u, ih _ v (by omega), Nat.xor_assoc]
    · simp [ih i hi (by omega)]

private lemma translated (m : ℕ) (x y : Vector) :
    (permute m (encode x) 7).testBit (encode y) = m.testBit (encode (x + y)) := by
  rw [permute_bit _ _ _ _ (small x) (small y) le_rfl,
    Nat.mod_eq_of_lt (show encode x < 2 ^ 7 from small x), xor, Nat.xor_comm]

private lemma follow {m i j x n : ℕ} (hi : i < n) (a : m.testBit i) (b : (row x i).testBit j) :
    (successors x m n).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [successors, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · left
      simpa [a] using b
    · exact Or.inr (ih h)

/-- The extension z belongs to the set selected for x and y. -/
def takes (x y z : Vector) : Prop := (row (encode x) (encode y)).testBit (encode z)

private lemma rules (x y : Vector) :
    row (encode x) (encode y) = row (encode y) (encode x) ∧
    row (encode x) (encode y) = row (encode x) (encode (x + y)) ∧
    indexOfRow (encode x) (encode y) < 876 ∧
    permute (row (encode x) (encode y)) (encode x) 7 = row (encode x) (encode y) ∧
    (third (encode x) (row (encode x) (encode y))).testBit (encode y) = false := by
  have hx := small x
  have k := at_index (checked ⟨encode x / 8, by omega⟩) (Nat.mod_lt (encode x) (by decide : 0 < 8))
  rw [Nat.div_add_mod] at k
  have ok := at_index (f := valid (encode x)) k (small y)
  rw [xor]
  simpa only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    and_assoc] using ok

variable {x y z w : Vector}

lemma swap (h : takes x y z) : takes y x z := by
  unfold takes at h ⊢
  rwa [← (rules x y).1]

lemma add (h : takes x y z) : takes x (x + y) z := by
  unfold takes at h ⊢
  rwa [← (rules x y).2.1]

lemma shift (h : takes x y z) : takes x y (x + z) := by
  unfold takes
  rwa [← translated, (rules x y).2.2.2.1]

private lemma mask_ok (x y : Vector) :
    let i := indexOfRow (encode x) (encode y)
    clean (mask i) = true ∧ bits 128 (mask i) = weight i := by
  have hi := (rules x y).2.2.1
  have a := at_index (clean_masks ⟨indexOfRow (encode x) (encode y) / 55, by omega⟩)
    (Nat.mod_lt (indexOfRow (encode x) (encode y)) (by decide : 0 < 55))
  rw [Nat.div_add_mod] at a
  simpa only [certified, Bool.and_eq_true, beq_iff_eq] using a

/-- No three selected extensions of one plane sum to zero. -/
lemma star (h : takes x y z) (k : takes x y w) : ¬takes x y (z + w) := by
  have a := (mask_ok x y).1
  unfold clean at a
  have b := at_index a (small z)
  change (row (encode x) (encode y)).testBit (encode z) = true at h
  unfold row at h
  rw [h, Bool.not_true, Bool.false_or] at b
  have t := congrArg (fun n : ℕ => n.testBit (encode w)) (beq_iff_eq.mp b)
  unfold takes row at k ⊢
  simpa [k, translated] using t

/-- For fixed x the relation y → z has no directed triangle. -/
lemma cycle (h : takes x y z) (g : takes x z w) (f : takes x w y) : False := by
  have e := (rules x y).2.2.2.2
  unfold takes at h g f
  cases a : row (encode x) (encode y) with
  | zero => simp [a] at h
  | succ m =>
    rw [a] at h
    rw [a, third, follow (small w) (follow (small z) h g) f] at e
    contradiction

private lemma sum_eq (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = count f n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [Finset.sum_range_succ, ih, count, Nat.add_comm]

private lemma sum_bits (m n : ℕ) :
    ∑ i ∈ Finset.range n, (m.testBit i).toNat = bits n m := by
  induction n generalizing m with
  | zero => simp [bits]
  | succ n ih =>
    rw [Finset.sum_range_succ', bits]
    simp only [Nat.testBit_succ, ih, Nat.testBit_zero]
    rw [Nat.add_comm]
    by_cases h : m % 2 = 1
    · simp [h]
    · simp [show m % 2 = 0 by omega]

private lemma vectors (f : ℕ → ℕ) :
    ∑ x : Vector, f (encode x) = ∑ i ∈ Finset.range 128, f i :=
  (Fintype.sum_equiv code _ (fun i => f i.val) (fun _ => rfl)).trans
    (Fin.sum_univ_eq_sum_range _ _)

private lemma average {α : Type} [Fintype α] (g : α → α → α → Bool) :
    (𝔼 p : α × α × α, ind (g p.1 p.2.1 p.2.2)) =
      ((∑ x, ∑ y, ∑ z, (g x y z).toNat : ℕ) : ℝ) / (Fintype.card α : ℝ) ^ 3 := by
  have e (b : Bool) : ind (b = true) = (b.toNat : ℝ) := by cases b <;> simp [ind]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  simp only [Fintype.sum_prod_type, e, Nat.cast_sum, Fintype.card_prod, Nat.cast_mul]
  ring

lemma frequency : (𝔼 p : Vector × Vector × Vector, ind (takes p.1 p.2.1 p.2.2)) =
    23891 / 65536 := by
  let g (i j k : ℕ) := (row i j).testBit k
  have a (x y : Vector) : (∑ z : Vector, (g (encode x) (encode y) (encode z)).toNat) =
      weight (indexOfRow (encode x) (encode y)) :=
    (vectors (fun z => (g (encode x) (encode y) z).toNat)).trans
      ((sum_bits _ _).trans (mask_ok x y).2)
  have b (i : ℕ) : (∑ y : Vector, weight (indexOfRow i (encode y))) =
      count (fun j => weight (indexOfRow i j)) 128 :=
    (vectors (fun j => weight (indexOfRow i j))).trans (sum_eq _ _)
  have c : (∑ x : Vector, count (fun j => weight (indexOfRow (encode x) j)) 128) = 764512 :=
    (vectors (fun i => count (fun j => weight (indexOfRow i j)) 128)).trans
      ((sum_eq _ _).trans size)
  refine (average (fun x y z => g (encode x) (encode y) (encode z))).trans ?_
  simp only [a, b, c, Fintype.card_congr code, Fintype.card_fin]
  norm_num

end Shannon.Layer.Active.Selection.Seven
