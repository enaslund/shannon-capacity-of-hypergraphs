module

public import Shannon.EdgeProduct
public import Shannon.EdgeCalc

@[expose] public section

/-!
# Reading the adaptive binary trees

The nodes are numbered in heap order. Each nonzero share marks a centre.
The checker enforces that every root-to-leaf path tests each position
once, and reconstructs the sets of centre masks while evaluating the
marked splits.
-/

namespace Shannon.Edge

open Tensor Target AdmCircuit

abbrev Entry := Centers × Term

def singles (ids : ℕ → ℕ) : List ℕ → Term
  | [] => Adm.frac 1 1
  | i::xs => prod (yt (ids i)) (singles ids xs)

def positions (P : Mask) : List ℕ :=
  if P ⊆ Finset.range 6 then (List.range 6).filter (· ∈ P) else P.sort

theorem positions_ok (P : Mask) : (positions P).Nodup ∧ (positions P).toFinset = P := by
  unfold positions
  split
  next h =>
    refine ⟨List.nodup_range.filter _, ?_⟩
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun hi => ⟨Finset.mem_range.mp (h hi), hi⟩⟩
  next => exact ⟨P.sort_nodup (· ≤ ·), Finset.sort_toFinset P (· ≤ ·)⟩

def charge (g : Grid) (ids : ℕ → ℕ) (P : Mask) (i : ℕ) :=
  prod (sy g (ids i)) (prod (xt (ids i)) (singles ids (positions P)))

def branches (g : Grid) (k : ℕ) (x y : Term) :=
  add (reset x.m (prod (pt g k) x)) (reset y.m (prod (qt g k) y))

def attach (g : Grid) (ids : ℕ → ℕ) (P : Mask) (i s : ℕ) (l r : Entry) : Option Entry :=
  let t := branches g (ids i) l.2 r.2
  let C := joined i l.1 r.1
  if s = 0 then some (C,t)
  else if Disjoint l.1 r.1 then
    some (insert ({i} : Mask) C,add t (reset (s*D) (charge g ids P i)))
  else none

def tree (g : Grid) (ids rule shares : ℕ → ℕ) : ℕ → Mask → ℕ → Option Entry
  | 0,P,_ => if P = ∅ then some (∅,lit 0) else none
  | k+1,P,n =>
    let i := rule n
    let T := P.erase i
    if i ∈ P then
      match tree g ids rule shares k T (2*n+1),tree g ids rule shares k T (2*n+2) with
      | some l,some r => attach g ids T i (shares n) l r
      | _,_ => none
    else none

variable {V : Global cap} {g : Grid} (d : Contacts V g)
  (ids rule shares : ℕ → ℕ)

theorem singles_ok (xs : List ℕ) (hn : xs.Nodup) :
    Valid (costs (coords d)) (singles ids xs) (∏ j ∈ xs.toFinset,d.Y (ids j)) := by
  induction xs with
  | nil =>
    simpa [singles] using (Adm.frac_ok (y := coords d) (m := 1) (d := 1) (by decide))
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hn
    simpa only [singles,List.toFinset_cons,Finset.prod_insert (show i ∉ xs.toFinset by simpa)]
      using (yt_ok d (ids i)).prod (ih hx)

theorem charge_ok (P : Mask) (i : ℕ) :
    Valid (costs (coords d)) (charge g ids P i)
      (q g (ids i)/d.Y (ids i)*(d.X (ids i)*(∏ j ∈ P,d.Y (ids j)))) := by
  refine (sy_ok d _).prod ((xt_ok d _).prod ?_)
  have h := singles_ok d ids (positions P) (positions_ok P).1
  rwa [(positions_ok P).2] at h

def Realized (a : ℝ) (P : Mask) (s : Bool) (t : Entry) :=
  ∃ c, Valid (costs (coords d)) t.2 c ∧ Earn d ids a P s t.1 c

variable {d ids} {a : ℝ}

private lemma pos {x : ℝ} {t : Term} (ha : 0 < a)
    (h : Valid (costs (coords d)) t x) : 0 < 1+a*x :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le h.1)

lemma attach_ok {P : Mask} {i w : ℕ} {l r t : Entry} {s : Bool}
    (ha : 0 < a) (hi : i ∉ P) (hl : Realized d ids a P (!s) l)
    (hr : Realized d ids a P s r) (he : attach g ids P i w l r = some t) :
    Realized d ids a (insert i P) s t := by
  obtain ⟨c,hc,lc⟩ := hl
  obtain ⟨e,he',re⟩ := hr
  have hb : Valid (costs (coords d)) (branches g (ids i) l.2 r.2)
      (p g (ids i)*c + q g (ids i)*e) :=
    Valid.add (nn (box d)) (reset_ok _ ((pt_ok d _).prod hc))
      (reset_ok _ ((qt_ok d _).prod he'))
  unfold attach at he
  dsimp only at he
  split at he
  · obtain rfl := Option.some.inj he
    exact ⟨_,hb,plain hi lc re (pos ha hb)⟩
  split at he
  next hd =>
    obtain rfl := Option.some.inj he
    have hu := Valid.add (nn (box d)) hb (reset_ok (w*D) (charge_ok d ids P i))
    exact ⟨_,hu,mark hi hd lc re ha (pos ha hu)⟩
  contradiction

lemma tree_ok (ha : 0 < a) (k : ℕ) {P : Mask} {n : ℕ} {t : Entry} (s : Bool)
    (he : tree g ids rule shares k P n = some t) :
    Realized d ids a P s t := by
  induction k generalizing P n s t with
  | zero =>
    rw [tree] at he
    split at he
    next hp =>
      subst P
      obtain rfl := Option.some.inj he
      exact ⟨0,by simpa only [AdmCircuit.mass,Nat.cast_zero,zero_div] using
        (literal (x := costs (coords d)) 0),empty d ids a s⟩
    contradiction
  | succ k ih =>
    rw [tree] at he
    split at he
    next hp =>
      split at he
      next l r hl hr =>
        have h := attach_ok ha (Finset.notMem_erase _ _) (ih (!s) hl) (ih s hr) he
        rwa [Finset.insert_erase hp] at h
      contradiction
    contradiction

end Shannon.Edge
