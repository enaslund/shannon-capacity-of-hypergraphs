module

public import Shannon.FlowerLanguage

@[expose] public section

/-!
# Excluding triples by an activation count

For any chosen subset of positions, store the set of possible totals
as a bit set. Each position has weight one, except those in mask
`z`, which have weight 33. The two masks may overlap. When the first
family is central on the chosen subset, the other two families must
share a total if there is a reading. On products, possible totals add.
-/

namespace Shannon.Flower.Wide.Product
open Parity

def Reading (q : Shape) (x y z : Word) := ∀ i, relation (q i) (x i) (y i) (z i)

variable {q : Shape} {x y z : Word}

lemma Reading.cycle (h : Reading q x y z) : Reading q y z x :=
  fun i => (rotate _ _ _ _ (h i)).1

lemma Reading.swap (h : Reading q x y z) : Reading q y x z :=
  fun i => (rotate _ _ _ _ (h i)).2

def contribution (q : Shape) (z i : ℕ) (d : Fin 4) :=
  activity (q i) d * if z.testBit i then 33 else 1

def tally (q : Shape) (m z : ℕ) (x : Word) :=
  ∑ i ∈ bits m, contribution q z i (x i)

lemma tally_merge (h : Apart x y) (q : Shape) (m z : ℕ) :
    tally q m z (merge x y) = tally q m z x + tally q m z y := by
  unfold tally
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [merge, contribution]
  rcases h i with e|e
  · simp [e, blank_activity]
  · by_cases t : x i = 0 <;> simp [e, t, blank_activity]

def shifts (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: l => (b <<< i) ||| shifts b l

def sums (a b : ℕ) :=
  if a = 1 then b else if b = 1 then a else
  if a = 2 then b <<< 1 else if b = 2 then a <<< 1 else
  if a = 4 then b <<< 2 else if b = 4 then a <<< 2 else
  if a ≤ b then shifts b a.bitIndices else shifts a b.bitIndices

lemma shift_bit {b j : ℕ} (i : ℕ) (e : b.testBit j = true) :
    (b <<< i).testBit (i + j) = true := by
  rw [Nat.testBit_shiftLeft]
  simp [e]

lemma shifts_bit {l : List ℕ} {b i j : ℕ} (h : i ∈ l) (e : b.testBit j = true) :
    (shifts b l).testBit (i + j) = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [shifts, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl (shift_bit _ e)
    · exact .inr (ih h)

lemma sums_bit {a b i j : ℕ} (h : a.testBit i = true) (e : b.testBit j = true) :
    (sums a b).testBit (i + j) = true := by
  have single {a i k : ℕ} (t : a.testBit i = true) (s : a = 2 ^ k) : k = i := by
    rwa [s, Nat.testBit_two_pow, decide_eq_true_eq] at t
  unfold sums
  split
  next g => rwa [← single (k := 0) h g, zero_add]
  split
  next g => rwa [← single (k := 0) e g, add_zero]
  split
  next g => rw [← single (k := 1) h g]; exact shift_bit _ e
  split
  next g => rw [← single (k := 1) e g, add_comm]; exact shift_bit _ h
  split
  next g => rw [← single (k := 2) h g]; exact shift_bit _ e
  split
  next g => rw [← single (k := 2) e g, add_comm]; exact shift_bit _ h
  split
  · exact shifts_bit (Nat.mem_bitIndices.mpr h) e
  · rw [add_comm]; exact shifts_bit (Nat.mem_bitIndices.mpr e) h

namespace Family

def totals (q : Shape) (m z : ℕ) : Family → ℕ
  | .empty => 0
  | .unit => 1
  | .single i d => if m.testBit i then 2 ^ (contribution q z i d) else 1
  | .union a b => a.totals q m z ||| b.totals q m z
  | .cross a b => sums (a.totals q m z) (b.totals q m z)

variable {a b c : Family}

lemma total (h : a.Has x) (q : Shape) (m z : ℕ) :
    (a.totals q m z).testBit (tally q m z x) = true := by
  induction a generalizing x with
  | empty => exact False.elim h
  | unit =>
    rw [Has] at h
    simp [h, tally, contribution, blank_activity, totals]
  | single i d =>
    rw [Has] at h
    have f (j) : contribution q z j (letter i d j) =
        if i = j then contribution q z j d else 0 := by
      by_cases e : i = j <;> simp [letter, e, contribution, blank_activity]
    rw [h, totals, tally]
    simp only [f, Finset.sum_ite_eq, bits, List.mem_toFinset, Nat.mem_bitIndices]
    split <;> simp
  | union a b l r =>
    rw [totals, Nat.testBit_or, Bool.or_eq_true]
    exact Or.imp l r (show a.Has x ∨ b.Has x from h)
  | cross a b l r =>
    rw [Has] at h
    obtain ⟨v, w, p, s, e, rfl⟩ := h
    rw [totals, tally_merge e]
    exact sums_bit (l p) (r s)

/-- Most requests use the same set of positions on an entire
subexpression. Reuse the ordinary tally in that case. -/
def ordinary (q : Shape) (a : Family) (m z : ℕ) : Bool :=
  let w := (a.info q).live
  (m &&& w == q.standard &&& w) && (z &&& w == 0)

def scan (q : Shape) (m z : ℕ) (a : Family) : ℕ :=
  if a.ordinary q m z then a.totals q q.standard 0 else
  match a with
  | .union u v => scan q m z u ||| scan q m z v
  | .cross u v => sums (scan q m z u) (scan q m z v)
  | t => t.totals q m z

private lemma narrow (h : a.Has x) (q : Shape) (m z : ℕ) :
    tally q m z x = tally q (m &&& (a.info q).live) (z &&& (a.info q).live) x := by
  unfold tally
  have sub : bits (m &&& (a.info q).live) ⊆ bits m := by
    intro i
    simp only [bits, List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_and, Bool.and_eq_true]
    exact And.left
  rw [← Finset.sum_subset sub]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [bits, List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_and, Bool.and_eq_true] at hi
    simp [contribution, Nat.testBit_and, hi.2]
  · intro i hi hj
    have e : x i = 0 := by
      by_contra k
      apply hj
      simp only [bits, List.mem_toFinset, Nat.mem_bitIndices,
        Nat.testBit_and, Bool.and_eq_true] at hi ⊢
      exact ⟨hi, (facts q h i).1 k⟩
    simp [contribution, e, blank_activity]

lemma scan_ok (h : a.Has x) (q : Shape) (m z : ℕ) :
    (a.scan q m z).testBit (tally q m z x) = true := by
  induction a generalizing x
  all_goals
    rw [scan]
    split
    next e =>
      simp only [ordinary, Bool.and_eq_true, beq_iff_eq] at e
      have h' := total h q q.standard 0
      rw [narrow h] at h' ⊢
      simpa only [e.1, e.2, Nat.zero_and] using h'
    all_goals try exact total h q m z
    all_goals try exact fun _ _ h1 => nomatch h1
  case union a b l r _ =>
    rw [Nat.testBit_or, Bool.or_eq_true]
    exact Or.imp l r (show a.Has x ∨ b.Has x from h)
  case cross a b l r _ =>
    rw [Has] at h
    obtain ⟨v, w, p, s, e, rfl⟩ := h
    rw [tally_merge e]
    exact sums_bit (l p) (r s)

def separate (q : Shape) (m z : ℕ) (a b c : Family) : Bool :=
  (a.info q).outside &&& m == 0 && b.scan q m z &&& c.scan q m z == 0

private lemma no_common {p r i : ℕ} (h : p &&& r = 0)
    (hp : p.testBit i = true) (hr : r.testBit i = true) : False := by
  have e : (p &&& r).testBit i = true := by rw [Nat.testBit_and, hp, hr]; rfl
  simp [h] at e

lemma separate_ok {m k : ℕ} (h : separate q m k a b c = true)
    (ha : a.Has x) (hb : b.Has y) (hc : c.Has z) (r : Reading q x y z) : False := by
  simp only [separate, Bool.and_eq_true, beq_iff_eq] at h
  have t : tally q m k y = tally q m k z := by
    apply Finset.sum_congr rfl
    intro i hi
    have he : (a.info q).outside.testBit i = false := by
      have hm : m.testBit i = true := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      exact Bool.eq_false_iff.mpr fun e => no_common h.1 e hm
    rw [contribution, contribution, through _ _ _ _ ((facts q ha i).2.2 he) (r i)]
  have ht := scan_ok hb q m k
  rw [t] at ht
  exact no_common h.2 ht (scan_ok hc _ _ _)

end Family
end Shannon.Flower.Wide.Product
