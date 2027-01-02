module

public import Shannon.Marker

/-!
# Checking the geometry of marked trees

At a split the digit forbids every reading of type 001. For triples
through a marker the remaining bit strings have to be identical, so
we check just the colors and the tags of equal-mask pairs. The same
three tests work at the outer signed gate.
-/

@[expose] public section
namespace Shannon.Marker

abbrev Area := List Word

def region (xs : Area) (x : Word) := x ∈ xs

def Supported (s : List ℕ) (xs : Area) :=
  ∀ ⦃x⦄, x ∈ xs → ∀ i, i ∉ s → x.mask.testBit i = false

def Centers (xs : Area) := ∀ ⦃x⦄, x ∈ xs → x.mask = 0

def apart (xs ys zs : Area) : Bool :=
  xs.all fun x => ys.all fun y => zs.all fun z =>
    y.mask != z.mask || !(decide (labels x y z))

def clear (xs ys zs : Area) := apart xs xs ys && apart xs xs zs && apart xs ys zs

structure Safe (s : List ℕ) (xs ys zs : Area) : Prop where
  left : Avoid (read s) (region xs) (region xs) (region ys)
  right : Avoid (read s) (region xs) (region xs) (region zs)
  cross : Avoid (read s) (region xs) (region ys) (region zs)

variable {s t : List ℕ} {xs ys zs : Area} {i : ℕ}

lemma Centers.supported (h : Centers xs) (s : List ℕ) : Supported s xs := by
  intro x hx i _
  rw [h hx, Nat.zero_testBit]

lemma Supported.permute (h : Supported s xs) (e : s.Perm t) : Supported t xs :=
  fun _ hx i hi => h hx i (mt e.mem_iff.mp hi)

private lemma equal_mask (hy : Supported s ys) (hz : Supported s zs)
    {x y z : Word} (hx : x.mask = 0) (ey : y ∈ ys) (ez : z ∈ zs) (h : read s x y z) :
    y.mask = z.mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : j ∈ s
  · have f := h.2 j e
    rw [hx, show bit 0 j = 0 by simp [bit]] at f
    have hh : bit y.mask j = bit z.mask j := by unfold Ak at f; grind
    unfold bit at hh
    cases h₁ : y.mask.testBit j <;> cases h₂ : z.mask.testBit j <;> simp_all
  · rw [hy ey j e, hz ez j e]

lemma apart_avoid (hx : Centers xs) (hy : Supported s ys) (hz : Supported s zs)
    (h : apart xs ys zs) : Avoid (read s) (region xs) (region ys) (region zs) := by
  intro x y z ex ey ez f
  simp only [apart, List.all_eq_true] at h
  have k := h x ex y ey z ez
  simp [equal_mask hy hz (hx ex) ey ez f, f.1] at k

lemma clear_safe (hx : Centers xs) (hy : Supported s ys) (hz : Supported s zs)
    (h : clear xs ys zs) : Safe s xs ys zs := by
  simp only [clear, Bool.and_eq_true] at h
  exact ⟨apart_avoid hx (hx.supported _) hy h.1.1, apart_avoid hx (hx.supported _) hz h.1.2,
    apart_avoid hx hy hz h.2⟩

/-- Set a fresh bit. The zero child needs no change to its masks. -/
def push (i : ℕ) (x : Word) : Word := { x with mask := x.mask ||| 2^i }

lemma push_ne {i j : ℕ} (h : i ≠ j) (x : Word) :
    (push i x).mask.testBit j = x.mask.testBit j := by
  simp [push, Nat.testBit_or, h]

lemma push_eq (i : ℕ) (x : Word) : (push i x).mask.testBit i = true := by
  simp [push, Nat.testBit_or]

lemma Supported.pushed (h : Supported s xs) (i : ℕ) :
    Supported (i::s) (xs.map (Marker.push i)) := by
  intro x hx j hj
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_cons, not_or] at hj
  rw [push_ne (Ne.symm hj.1), h hy j hj.2]

lemma Supported.join (hx : Supported s xs) (hy : Supported s ys) (hz : Supported s zs)
    (i : ℕ) : Supported (i::s) (ys ++ xs.map (push i) ++ zs.map (push i)) := by
  intro x hx' j hj
  rcases List.mem_append.mp hx' with h|h
  · rcases List.mem_append.mp h with h|h
    · exact hy h j fun e => hj (List.mem_cons_of_mem _ e)
    · exact hx.pushed i h j hj
  · exact hz.pushed i h j hj

lemma zero_zero_one (hi : i ∉ s) (hy : Supported s ys) (zs : Area) :
    Avoid (read (i::s)) (region ys) (region ys) (region (zs.map (push i))) := by
  intro x y z ex ey ez h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ez
  have k := h.2 i List.mem_cons_self
  simp [bit, hy ex i hi, hy ey i hi, push_eq, Ak] at k

lemma push_bit {j : ℕ} (h : i ∉ s) (hj : j ∈ s) (x : Word) :
    bit (push i x).mask j = bit x.mask j := by
  have e : i ≠ j := by rintro rfl; contradiction
  rw [bit, push_ne e]; rfl

lemma push_read (hi : i ∉ s) {x y z : Word}
    (h : read (i::s) (push i x) (push i y) (push i z)) : read s x y z := by
  refine ⟨h.1, fun j hj => ?_⟩
  simpa only [push_bit hi hj] using h.2 j (List.mem_cons_of_mem _ hj)

lemma Avoid.push_all (hi : i ∉ s) (e : Avoid (read s) (region xs) (region ys) (region zs)) :
    Avoid (read (i::s)) (region (xs.map (push i))) (region (ys.map (push i)))
      (region (zs.map (push i))) := by
  intro x y z ex ey ez h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ex
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ey
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ez
  exact e hu hv hw (push_read hi h)

lemma Avoid.push_two (hi : i ∉ s) (e : Avoid (read s) (region xs) (region ys) (region zs)) :
    Avoid (read (i::s)) (region (xs.map (push i))) (region (ys.map (push i))) (region zs) := by
  intro x y z ex ey ez h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ex
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ey
  refine e hu hv ez ⟨h.1, fun j hj => ?_⟩
  simpa only [push_bit hi hj] using h.2 j (List.mem_cons_of_mem _ hj)

def center (t : Tag) : Word := ⟨0,0,t⟩

def extra (m : Option Tag) : Area := m.toList.map center

lemma extra_centers (m : Option Tag) : Centers (extra m) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  rfl

/-- One tag per branch. Both realize the same numerical price. -/
abbrev Mark := Option (Tag × Tag)

def choose (b : Bool) (m : Mark) : Option Tag :=
  m.map fun p => if b then p.2 else p.1

def cost (m : Mark) : Option ℕ := (choose false m).map fixed

inductive Plan
  | tip
  | fork (i : ℕ) (m : Mark) (left right : Plan)

namespace Plan

def positions : Plan → List ℕ
  | tip => []
  | fork i _ l _ => i :: l.positions

def table (b : Bool) : Plan → Bool → Area
  | tip, p => [⟨if p then 2 else 1, 0, 3, 3⟩]
  | fork i m l r, p =>
    table b l p ++ (extra (choose b m)).map (push i) ++ (table b r (!p)).map (push i)

/-- Check the selected side b, with p indicating the color at the zero mask. -/
def check (b : Bool) : Plan → Bool → Bool
  | tip, _ => true
  | fork i m l r, p =>
    decide (i ∉ l.positions) && decide (r.positions.Perm l.positions) &&
    ((choose b m).map fixed == cost m) &&
    clear (extra (choose b m)) (l.table b p) (r.table b (!p)) &&
    check b l p && check b r (!p)

def ok (T : Plan) := T.check false false && T.check true true &&
  clear (extra (some (0,0))) (T.table false false) (T.table true true)

lemma check_fork {b p : Bool} {m : Mark} {l r : Plan} :
    (fork i m l r).check b p ↔ i ∉ l.positions ∧ r.positions.Perm l.positions ∧
    (choose b m).map fixed = cost m ∧ clear (extra (choose b m)) (l.table b p) (r.table b (!p)) ∧
    l.check b p ∧ r.check b (!p) := by
  simp [check, and_assoc]

lemma supported {b p : Bool} {T : Plan} (h : T.check b p) :
    Supported T.positions (T.table b p) := by
  induction T generalizing p with
  | tip =>
    intro x hx i _
    simp only [table, List.mem_singleton] at hx
    simp [hx]
  | fork i m l r L R =>
    obtain ⟨_,e,_,_,hl,hr⟩ := check_fork.mp h
    exact Supported.join ((extra_centers _).supported _) (L hl) ((R hr).permute e) _

end Plan
end Shannon.Marker
