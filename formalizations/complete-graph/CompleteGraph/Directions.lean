module

public import CompleteGraph.Rank

@[expose] public section

/-!
# Certifying the first three rank increases over the four-element field

A nonzero new direction raises the rank until it reaches the dimension.
For up to two previous columns a separating function can be checked
by searching the 64 coefficient vectors. Use the zero direction for
an absent previous column.
-/

namespace Shannon.Complete.Trial.Rank

def fresh (b : Bool) (x y z : Color) : Prop :=
  z ≠ 0 ∧ (b = true ∨ z.val < 6) ∧ x ≠ z ∧ y ≠ z ∧
    (b = true ∨ x = y ∨ x = 0 ∨ y = 0)

instance (b : Bool) (x y z : Color) : Decidable (fresh b x y z) := by
  unfold fresh
  infer_instance

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 20000 in
theorem separates : ∀ (b : Bool) (x y z : Color), fresh b x y z →
    ∃ j : Fin 64, (decode j.val).dot (column b x) = 0 ∧
      (decode j.val).dot (column b y) = 0 ∧ (decode j.val).dot (column b z) = 1 := by
  decide +kernel

def credit (b : Bool) (j : Fin 3) (x y z : Color) : ℕ :=
  if j.val = 0 then if fresh b 0 0 x then 1 else 0
  else if j.val = 1 then if fresh b 0 x y then 1 else 0
  else if fresh b x y z then 1 else 0

variable {n : ℕ} (hn : 3 ≤ n)

def ix (hn : 3 ≤ n) (j : Fin 3) : Fin n := j.castLE hn

lemma credit_le (b : Bool) (w : Fin n → Color) (j : Fin 3) :
    (credit b j (w (ix hn 0)) (w (ix hn 1)) (w (ix hn 2)) : ℝ) ≤ flag b w (ix hn j) := by
  have eq (i : Fin n) (j : Fin 3) (h : i.val = j.val) : i = ix hn j := Fin.ext h
  fin_cases j
  · change ((if fresh b 0 0 (w (ix hn 0)) then 1 else 0 : ℕ) : ℝ) ≤ _
    split
    · next h =>
      obtain ⟨j,_,_,one⟩ := separates _ _ _ _ h
      have hit : Hit b w (ix hn 0) :=
        ⟨_,direction b w (decode j.val),one,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
      simp [flag,hit]
    · simpa using flag_nonneg b w (ix hn 0)
  · change ((if fresh b 0 (w (ix hn 0)) (w (ix hn 1)) then 1 else 0 : ℕ) : ℝ) ≤ _
    split
    · next h =>
      obtain ⟨j,_,zero,one⟩ := separates _ _ _ _ h
      have hit : Hit b w (ix hn 1) := by
        refine ⟨_,direction b w (decode j.val),one,?_⟩
        intro i hi
        change i.val < 1 at hi
        rwa [eq i 0 (show i.val = 0 by omega)]
      simp [flag,hit]
    · simpa using flag_nonneg b w (ix hn 1)
  · change ((if fresh b (w (ix hn 0)) (w (ix hn 1)) (w (ix hn 2)) then 1 else 0 : ℕ) : ℝ) ≤ _
    split
    · next h =>
      obtain ⟨j,zero,first,one⟩ := separates _ _ _ _ h
      have hit : Hit b w (ix hn 2) := by
        refine ⟨_,direction b w (decode j.val),one,?_⟩
        intro i hi
        change i.val < 2 at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|r
        · rwa [eq i 0 (show i.val = 0 by omega)]
        · rwa [eq i 1 r]
      simp [flag,hit]
    · simpa using flag_nonneg b w (ix hn 2)

end Shannon.Complete.Trial.Rank
