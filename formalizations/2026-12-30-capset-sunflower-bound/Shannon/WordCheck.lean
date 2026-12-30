module

public import Shannon.Ternary

@[expose] public section

/-! # Pair completion for labelled families of seven-coordinate words -/

namespace Shannon.WordCheck
open Ternary

private lemma mask_mem {z : Word} {l : List Word} (hz : z ∈ l) :
    (mask l).testBit (index z) = true := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.mem_cons] at hz
    change Nat.testBit (mask l ||| (1 <<< index a)) _ = true
    rcases hz with rfl | h
    · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
    · simp [ih h]

/-- A path is forbidden for the third word if the first separation
would violate a quotient. A repeated path is handled by the diagonal. -/
def forbidden (crossing : ℕ → ℕ → ℕ → Bool) (i j : ℕ) (rows : List (ℕ × List Word)) : ℕ :=
  rows.foldr (fun r s => if crossing i j r.1 then s else s ||| mask r.2) 0

private theorem forbidden_mem {crossing : ℕ → ℕ → ℕ → Bool} (rows : List (ℕ × List Word))
    (i j k : ℕ) (zs : List Word) (hz : (k,zs) ∈ rows) (z : Word) (h : z ∈ zs) (h' : crossing i j k = false) :
    Nat.testBit (forbidden crossing i j rows) (index z) = true := by
  induction rows with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.mem_cons] at hz
    change Nat.testBit (if crossing i j a.1 then forbidden crossing i j l else
      forbidden crossing i j l ||| mask a.2) (index z) = true
    rcases hz with rfl | hx
    · simp [h', mask_mem h]
    · split <;> simp [ih hx]

/-- Distinct words at one leaf must be independent. A triple of equal
words at different paths still has to pass the label test. Skip the
reverse order and any pair with no forbidden completions. -/
def compareRows (leaves : List (ℕ × List Word)) (crossing : ℕ → ℕ → ℕ → Bool)
    (u v : ℕ × List Word) : Bool :=
  if v.1 < u.1 then true else
  let ban := forbidden crossing u.1 v.1 leaves
  let other := forbidden crossing u.1 v.1 (leaves.filter (fun r => r.1 != u.1))
  if ban == 0 then true else
  u.2.all fun x => v.2.all fun y =>
    if u.1 == v.1 && x == y then !(other.testBit (index x))
    else !(ban.testBit (index (third x y)))

theorem checkHead {α : Type} {p : α → Bool} {a : α} {l : List α}
    (ha : p a = true) (hl : l.all p = true) : (a :: l).all p = true := by
  simp [ha, hl]

private theorem check_le {leaves : List (ℕ × List Word)} {crossing : ℕ → ℕ → ℕ → Bool}
    (wellformed : leaves.all (fun r => r.2.all valid) = true)
    (all_pairs : leaves.all (fun u => leaves.all (compareRows leaves crossing u)) = true)
    (i j k : ℕ) (xs ys zs : List Word)
    (hi : (i,xs) ∈ leaves) (hj : (j,ys) ∈ leaves) (hk : (k,zs) ∈ leaves)
    (x y z : Word) (hx : x ∈ xs) (hy : y ∈ ys) (hz : z ∈ zs)
    (hle : i ≤ j) (h : ∀ l, C3 (digit x l) (digit y l) (digit z l)) :
    crossing i j k = true ∨ (i=j ∧ j=k ∧ x=y ∧ y=z) := by
  have av (r : ℕ) (xs : List Word) (hr : (r,xs) ∈ leaves) (x : Word) (h : x ∈ xs) :
      valid x = true :=
    List.all_eq_true.mp (List.all_eq_true.mp wellformed (r,xs) hr) x h
  have hx' := av _ _ hi _ hx
  have he := complete hx' (av _ _ hj _ hy) (av _ _ hk _ hz) h
  have hc : compareRows leaves crossing (i,xs) (j,ys) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp all_pairs (i,xs) hi) (j,ys) hj
  by_cases hyes : crossing i j k = true
  · exact Or.inl hyes
  have hno : crossing i j k = false := by simpa using hyes
  have hne : forbidden crossing i j leaves ≠ 0 := by
    intro e
    have ht := forbidden_mem leaves i j k zs hk _ hz hno
    simp [e] at ht
  simp only [compareRows,not_lt.mpr hle,ite_false,beq_iff_eq,hne] at hc
  have hd := List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  right
  split at hd
  · rename_i cond
    obtain ⟨rfl,rfl⟩ := cond
    have he' : third x x = x := complete hx' hx' hx' (fun _ => C3_diag _)
    rw [he'] at he
    subst z
    by_cases hi' : k = i
    · exact ⟨rfl,hi'.symm,rfl,rfl⟩
    · have hk' : (k,zs) ∈ leaves.filter (fun r => r.1 != i) :=
        List.mem_filter.mpr ⟨hk, by simpa using hi'⟩
      have hb := forbidden_mem _ i i k zs hk' _ hz hno
      simp [hb] at hd
  · have hb := forbidden_mem leaves i j k zs hk _ hz hno
    simp [he,hb] at hd

/-- Only one orientation of each pair needs testing. -/
def orient (test : ℕ → ℕ → ℕ → Bool) (i j k : ℕ) : Bool :=
  if j < i then test j i k else test i j k

theorem check {leaves : List (ℕ × List Word)} {crossing : ℕ → ℕ → ℕ → Bool}
    (wellformed : leaves.all (fun r => r.2.all valid) = true)
    (all_pairs : leaves.all (fun u => leaves.all (compareRows leaves crossing u)) = true)
    (i j k : ℕ) (xs ys zs : List Word)
    (hi : (i,xs) ∈ leaves) (hj : (j,ys) ∈ leaves) (hk : (k,zs) ∈ leaves)
    (x y z : Word) (hx : x ∈ xs) (hy : y ∈ ys) (hz : z ∈ zs)
    (h : ∀ l, C3 (digit x l) (digit y l) (digit z l)) :
    orient crossing i j k = true ∨ (i=j ∧ j=k ∧ x=y ∧ y=z) := by
  unfold orient
  split
  next hji =>
    have e := check_le wellformed all_pairs j i k ys xs zs hj hi hk y x z hy hx hz hji.le
      (by intro l; simpa only [C3,add_comm (digit x l) (digit y l)] using h l)
    rcases e with v|⟨rfl,rfl,rfl,rfl⟩
    · exact Or.inl v
    · exact Or.inr ⟨rfl,rfl,rfl,rfl⟩
  next hji =>
    exact check_le wellformed all_pairs i j k xs ys zs hi hj hk x y z hx hy hz
      (le_of_not_gt hji) h

end Shannon.WordCheck
