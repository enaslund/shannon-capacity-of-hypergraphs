module

public import F5Lines.Exchange

/-!
# Meeting at a common rank

The first two columns determine four rank differences modulo 12. The
last three must give their negatives. For each possible first column
we store the possible keys as bits of a natural number. Their union
lets us skip triples with no match.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark

def key (r : Row → ℕ) :=
  let x := r 0
  (r 1 + 12 - x) % 12 + 12*((r 2 + 12 - x) % 12) +
    144*((r 3 + 12 - x) % 12) + 1728*((r 4 + 12 - x) % 12)

def key₂ (a b : ℕ) := key fun i => rank (col a i) + rank (col b i)

def key₃ (c d e : ℕ) := key fun i => 12 - (rank (col c i) + rank (col d i) + rank (col e i))

def gather (l : List ℕ) (f : ℕ → ℕ) := l.foldr (fun a x => f a ||| x) 0

theorem gather_mem {a k : ℕ} {l : List ℕ} {f : ℕ → ℕ}
    (ha : a ∈ l) (h : (f a).testBit k = true) : (gather l f).testBit k = true := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [gather, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .inl h
    · exact .inr (ih ha)

def board (a b c d e : ℕ) : Grid := ![col a, col b, col c, col d, col e]

private theorem match_key {a b c d e : ℕ} {q} (h : Admissible 5 (board a b c d e) q) :
    key₂ a b = key₃ c d e := by
  have he (i : Row) :
      (rank (col a i) + rank (col b i) + 12 - (rank (col a 0) + rank (col b 0))) % 12 =
      ((12 - (rank (col c i) + rank (col d i) + rank (col e i))) + 12 -
        (12 - (rank (col c 0) + rank (col d 0) + rank (col e 0)))) % 12 := by
    have hr := h.ranks i i.isLt
    simp only [score, Fin.sum_univ_five] at hr
    change (rank (col a i) + rank (col b i) + rank (col c i) + rank (col d i) +
        rank (col e i)) % 12 = (rank (col a 0) + rank (col b 0) + rank (col c 0) +
        rank (col d 0) + rank (col e 0)) % 12 at hr
    have := rank_le (col a 0)
    have := rank_le (col b 0)
    have := rank_le (col c 0)
    have := rank_le (col d 0)
    have := rank_le (col e 0)
    have := rank_le (col c i)
    have := rank_le (col d i)
    have := rank_le (col e i)
    omega
  simp only [key₂, key₃, key, he]

def keys (bb a : ℕ) := gather (entries bb) fun b => 1 <<< (key₂ a b)

def matchAll (aa bb : ℕ) (cc dd ee : List ℕ) : Bool :=
  let possible := gather (entries aa) (keys bb)
  cc.all fun c => dd.all fun d => ee.all fun e =>
    let k := key₃ c d e
    !(possible.testBit k) || (entries aa).all fun a =>
      !((keys bb a).testBit k) || (entries bb).all fun b =>
        (key₂ a b != k) || conflict 5 (board a b c d e)

def small (r aa bb : ℕ) : Bool :=
  (entries aa).all fun a => (entries bb).all fun b => finish r (board a b 0 0 0)

def slot (p : Row → ℕ) (j : Row) := mask fun i => p i == j.val

def search (p : Row → ℕ) : Bool :=
  matchAll (slot p 0) (slot p 1) (entries (slot p 2)) (entries (slot p 3)) (entries (slot p 4))

/-- The number 5 in p designates an unmarked row. -/
def located (M : Grid) (p : Row → ℕ) : Prop :=
  ∀ j, pack (M j) ∈ entries (slot p j)

private theorem board_eq (M : Grid) :
    board (pack (M 0)) (pack (M 1)) (pack (M 2)) (pack (M 3)) (pack (M 4)) = M := by
  simp only [board, unpack, eta5]

theorem impossible {M : Grid} {q p} (h : Admissible 5 M q)
    (l : located M p) (hs : search p = true) : False := by
  rw [← board_eq M] at h
  have he := match_key h
  let k := key₃ (pack (M 2)) (pack (M 3)) (pack (M 4))
  have ha : (keys (slot p 1) (pack (M 0))).testBit k = true := by
    apply gather_mem (l 1)
    simp [he, k, Nat.one_shiftLeft]
  have hg := gather_mem (f := keys (slot p 1)) (l 0) ha
  unfold k at ha hg
  simp only [search, matchAll, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at hs
  have s := (hs _ (l 2) _ (l 3) _ (l 4)).resolve_left (by simp [hg])
  have u := (s _ (l 0)).resolve_left (by simp [ha])
  exact no_conflict h ((u _ (l 1)).resolve_left (not_not.mpr he))

theorem short {r : ℕ} {M : Grid} {q p} (h : Admissible r M q) (l : located M p)
    (hz : slot p 2 = 0 ∧ slot p 3 = 0 ∧ slot p 4 = 0)
    (hs : small r (slot p 0) (slot p 1) = true) : r = 2 ∧ mixed M = true := by
  have hk (j) (hj : slot p j = 0) : pack (M j) = 0 := by
    have a := l j
    rw [hj] at a
    exact List.mem_singleton.mp a
  apply result h
  simp only [small, List.all_eq_true] at hs
  have he := board_eq M
  rw [hk 2 hz.1, hk 3 hz.2.1, hk 4 hz.2.2] at he
  exact he ▸ hs _ (l 0) _ (l 1)

end Shannon.Lines.Mark
