module

public import F11.Overlap

/-!
# Scanning an ordered row from the end

Leaves collect the prefixes with a given successor tag. Internal
nodes store the union of their children's masks. An empty intersection
discharges all pairs below the two nodes at once.
-/

@[expose] public section
namespace Shannon.F11.Overlap

inductive Tree
  | leaf (i : ℕ) (m : Marks)
  | fork (cut : ℕ) (l r : Tree) (m : Marks)

namespace Tree

def marks : Tree → Marks
  | leaf _ m | fork _ _ _ m => m

def join (k : ℕ) (l r : Tree) := fork k l r (l.marks.union r.marks)

def put (i : ℕ) (m : Marks) : Tree → Tree
  | leaf j n =>
    if i = j then leaf i (m.union n)
    else if i < j then join j (leaf i m) (leaf j n) else join i (leaf j n) (leaf i m)
  | fork k l r _ =>
    if i < k then join k (put i m l) r else join k l (put i m r)

def has (i : ℕ) (p : Point) : Tree → Prop
  | leaf j m => i = j ∧ m.has p
  | fork _ l r m => m.has p ∧ (has i p l ∨ has i p r)

variable {i j : ℕ} {m : Marks} {p : Point} {t : Tree}

lemma marked (h : has i p t) : t.marks.has p := by
  cases t
  · exact h.2
  · exact h.1

lemma left (h : has i p t) (k : ℕ) (r : Tree) : has i p (join k t r) :=
  ⟨Marks.include_left (marked h) _, .inl h⟩

lemma right (h : has i p t) (k : ℕ) (l : Tree) : has i p (join k l t) :=
  ⟨Marks.include_right _ (marked h), .inr h⟩

lemma inserted (h : m.has p) (i : ℕ) (t : Tree) : has i p (put i m t) := by
  induction t with
  | leaf j n =>
    rw [put]
    split_ifs
    · exact ⟨rfl,Marks.include_left h _⟩
    · exact left (t := leaf i m) ⟨rfl,h⟩ _ _
    · exact right (t := leaf i m) ⟨rfl,h⟩ _ _
  | fork _ _ _ _ hl hr =>
    rw [put]
    split
    · exact left hl _ _
    · exact right hr _ _

lemma keep (h : has i p t) (j : ℕ) (m : Marks) : has i p (put j m t) := by
  induction t with
  | leaf k n =>
    rw [put]
    split_ifs with e
    · exact ⟨h.1.trans e.symm,Marks.include_right _ h.2⟩
    · exact right h _ _
    · exact left h _ _
  | fork _ _ _ _ hl hr =>
    rw [put]
    rcases h.2 with a | b <;> split
    · exact left (hl a) _ _
    · exact left a _ _
    · exact right b _ _
    · exact right (hr b) _ _

end Tree

/-- No guard can use the short block (tag 188). -/
def accept (g : Table) (i j k : ℕ) : Bool :=
  i != 188 && j != 188 && k != 188 && g.contains i (mulTag 9 j) k

def checkRight (g : Table) (i j : ℕ) (a : Marks) (q : Point) : Tree → Bool
  | .leaf k b => disjoint a b q || accept g i j k
  | .fork _ l r b => disjoint a b q ||
      (checkRight g i j a q l && checkRight g i j a q r)

def checkPair (g : Table) (j : ℕ) (q : Point) (t : Tree) : Tree → Bool
  | .leaf i a => checkRight g i j a q t
  | .fork _ l r a => disjoint a t.marks q ||
      (checkPair g j q t l && checkPair g j q t r)

variable {g : Table} {i j k : ℕ} {s t : Tree} {p q r : Point}

private lemma right_ok {a : Marks} (ha : a.has p) (ht : Tree.has k r t) (h : p.ap q r)
    (test : checkRight g i j a q t = true) : accept g i j k = true := by
  have he := overlap ha (Tree.marked ht) h
  induction t with
  | leaf l b =>
    obtain rfl := ht.1
    rw [Tree.marks] at he
    simpa only [checkRight,he,Bool.false_or] using test
  | fork _ _ _ _ hl hr =>
    rw [Tree.marks] at he
    rw [checkRight,he,Bool.false_or,Bool.and_eq_true] at test
    exact ht.2.elim (fun h' => hl h' test.1 (overlap ha (Tree.marked h') h))
      (fun h' => hr h' test.2 (overlap ha (Tree.marked h') h))

lemma pair_ok (hs : Tree.has i p s) (ht : Tree.has k r t) (h : p.ap q r)
    (test : checkPair g j q t s = true) : accept g i j k = true := by
  induction s with
  | leaf l b =>
    obtain rfl := hs.1
    exact right_ok hs.2 ht h test
  | fork _ _ _ _ hl hr =>
    rw [checkPair,overlap hs.1 (Tree.marked ht) h,Bool.false_or,Bool.and_eq_true] at test
    exact hs.2.elim (fun h' => hl h' test.1) (fun h' => hr h' test.2)

def tree : List Block → Tree
  | [] => .leaf 0 ⟨0,0⟩
  | b :: l => Tree.put b.tag (mark b.tests) (tree l)

lemma in_tree {a : Block} {l : List Block} (ha : a ∈ l) (hp : p ∈ a.tests) :
    Tree.has a.tag p (tree l) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Tree.inserted (mark_has hp) _ _
    · exact Tree.keep (ih ha) _ _

def scan (g : Table) : List Block → Bool
  | [] => true
  | b :: r =>
    (b.tests.all fun q => checkPair g b.tag q (tree r) (tree (b :: r))) && scan g r

theorem ordered_of_scan {l : List Block} (h : scan g l = true) : Ordered g l := by
  intro b s hb a ha c hc x hx y hy z hz e
  obtain ⟨u,rfl⟩ := hb
  have base : scan g (b :: s) = true := by
    induction u with
    | nil => exact h
    | cons _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp base).1 y hy
  have ok := pair_ok (in_tree ha hx) (in_tree hc hz) e hit
  simpa only [accept,Bool.and_eq_true,bne_iff_ne,and_assoc] using ok

end Shannon.F11.Overlap
