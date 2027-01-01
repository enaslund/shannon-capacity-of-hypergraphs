module

public import F11.Sites

/-!
# Checking projected orders with bit masks

For fixed midpoint and right endpoint, a column mask marks every
possible left endpoint. Intersect the masks, then discard positions
earlier than the midpoint. The result must be empty unless the
right endpoint follows the midpoint at the same recursive site.
-/

@[expose] public section
namespace Shannon.F11.Sites

abbrev Views := List (List (List F))

/-- Eleven bit masks separated by a stride `w`. -/
def flags (w : ℕ) : List F → ℕ
  | [] => 0
  | a :: s => 2 ^ (a.val * w) ||| flags w s

def column (w : ℕ) : Views → ℕ
  | [] => 0
  | a :: s => flags w (a.headD []) ||| (column w s <<< 1)

def joinBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: s => f a ||| joinBits f s

def matching (w col : ℕ) (ys zs : List F) :=
  joinBits (fun y => joinBits (fun z => col >>> ((y+y-z).val * w)) zs) ys

def candidates (w : ℕ) (as : Views) : List (List F) → List (List F) → ℕ
  | b :: bs, c :: cs => matching w (column w as) b c &&&
      candidates w (as.map List.tail) bs cs
  | _, _ => 2^w - 1

def checkFrom (w : ℕ) (as : Views) (extra : List Entry) : List Entry → ℕ → Bool
  | [], _ => true
  | b :: r, k =>
    ((r ++ extra).all fun c => decide (follows b c) ||
      (candidates w as (view b) (view c) >>> k == 0)) && checkFrom w as extra r (k+1)

def check (l extra : List Entry) :=
  checkFrom (l ++ extra).length ((l ++ extra).map view) extra l 0

private lemma flags_has (w : ℕ) {x : F} {s : List F} (h : x ∈ s) :
    (flags w s).testBit (x.val * w) = true := by
  induction s with
  | nil => cases h
  | cons a s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [flags,Nat.testBit_or]
    · simp [flags,Nat.testBit_or,ih h]

private lemma column_has (w : ℕ) (l r : Views) {a : List (List F)} {x : F}
    (h : x ∈ a.headD []) :
    (column w (l ++ a :: r)).testBit (x.val * w + l.length) = true := by
  induction l with
  | nil => simp only [List.nil_append,List.length_nil,Nat.add_zero,column,
      Nat.testBit_or,flags_has w h,Bool.true_or]
  | cons b l ih =>
    simp [column,Nat.testBit_or,Nat.testBit_shiftLeft,← Nat.add_assoc,ih]

private lemma join_has {α : Type} {f : α → ℕ} {s : List α} {x : α} {i : ℕ}
    (h : x ∈ s) (e : (f x).testBit i = true) : (joinBits f s).testBit i = true := by
  induction s with
  | nil => cases h
  | cons a s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [joinBits,Nat.testBit_or,e]
    · simp [joinBits,Nat.testBit_or,ih h]

private lemma retains {w : ℕ} (l r : Views) (hw : l.length < w)
    {a b c : List (List F)} {t : Box} {x y z : Word}
    (hx : x ∈ space (box a ++ t)) (hy : y ∈ space (box b ++ t))
    (hz : z ∈ space (box c ++ t)) (h : AP x y z)
    (ha : a.length = b.length) (hc : b.length = c.length) :
    (candidates w (l ++ a :: r) b c).testBit l.length = true := by
  induction b generalizing l r a c x y z with
  | nil => simp [candidates,Nat.testBit_two_pow_sub_one,hw]
  | cons j b ih =>
    cases a with
    | nil => simp at ha
    | cons i a =>
      cases c with
      | nil => simp at hc
      | cons k c =>
        obtain ⟨u,hu,_,hx',rfl⟩ := space_cases hx
        obtain ⟨v,hv,_,hy',rfl⟩ := space_cases hy
        obtain ⟨q,hq,_,hz',rfl⟩ := space_cases hz
        rw [candidates,Nat.testBit_and,Bool.and_eq_true]
        constructor
        · refine join_has (List.mem_toFinset.mp hv) (join_has (List.mem_toFinset.mp hq) ?_)
          have e : v+v-q = u := sub_eq_iff_eq_add.mpr h.1.symm
          rw [Nat.testBit_shiftRight,e]
          exact column_has w l r (List.mem_toFinset.mp hu)
        · simpa only [List.map_append,List.map_cons,List.tail_cons,List.length_map] using
            ih (l.map List.tail) (r.map List.tail) (by simpa using hw) hx' hy' hz' h.2
              (by simpa using ha) (by simpa using hc)

theorem checked {l extra : List Entry}
    (len : ∀ a ∈ l ++ extra, ∀ b ∈ l ++ extra, (view a).length = (view b).length)
    (h : check l extra = true) : Test l extra := by
  intro b r hs a ha c hc t x y z hx hy hz he
  obtain ⟨pre,rfl⟩ := hs
  have hrow (as : Views) (w k : ℕ) (s : List Entry)
      (ht : checkFrom w as extra (s ++ b :: r) k = true) :
      checkFrom w as extra (b :: r) (k + s.length) = true := by
    induction s generalizing k with
    | nil => exact ht
    | cons a s ih =>
      rw [List.cons_append,checkFrom,Bool.and_eq_true] at ht
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
      exact ih (k+1) ht.2
  unfold check at h
  have h' := hrow _ _ _ _ h
  rw [checkFrom,Bool.and_eq_true,zero_add] at h'
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h'.1 c hc) with ok | bad
  · exact of_decide_eq_true ok
  rw [List.append_assoc,List.cons_append] at len bad
  have hb := List.mem_append_right pre (List.mem_cons_self (a := b) (l := r ++ extra))
  have ha' := len a (List.mem_append_right pre ha) b hb
  have hc' := len b hb c (List.mem_append_right pre (List.mem_cons_of_mem _ hc))
  obtain ⟨s,u,e⟩ := List.mem_iff_append.mp ha
  rw [e,← List.append_assoc,List.map_append,List.map_cons,beq_iff_eq] at bad
  have hbit := retains (w := (pre ++ s ++ a :: u).length)
    ((pre ++ s).map view) (u.map view) (by simp) hx hy hz he ha' hc'
  have zero := congrArg (fun k : ℕ => k.testBit s.length) bad
  simp only [List.length_map,List.length_append] at hbit
  simp only [Nat.testBit_shiftRight,List.length_append] at zero
  rw [hbit] at zero
  simp at zero

end Shannon.F11.Sites
