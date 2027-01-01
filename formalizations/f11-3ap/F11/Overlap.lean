module

public import F11.Blocks

/-!
# A progression test on three-digit prefixes

Use base 22 so the unreduced sum of two digits fits in one place.
One mask stores points directly. A second stores reflected points at
all eight offsets obtained by optionally adding 11 in each place.
A single translation and intersection now test all endpoint pairs
for a specified midpoint.
-/

@[expose] public section
namespace Shannon.F11.Overlap

def pos (x y z : ℕ) := x + 22*y + 484*z
def key (p : Point) := pos p.x.val p.y.val p.z.val
def mirror (p : Point) := pos (10-p.x.val) (10-p.y.val) (10-p.z.val)
def offset (x : F) := 10 - (x+x).val
def shift (p : Point) := pos (offset p.x) (offset p.y) (offset p.z)

def copies := (1 + 2^11) * (1 + 2^242) * (1 + 2^5324 : ℕ)

private lemma carry {x y z : F} (h : P11 x y z) :
    ∃ i ∈ [0,11], x.val + offset y = 10-z.val+i := by
  have hx := ZMod.val_lt x
  have hz := ZMod.val_lt z
  have he : (x+z).val = (y+y).val := congrArg ZMod.val h
  rw [ZMod.val_add] at he
  unfold offset
  by_cases hl : x.val+z.val < 11
  · exact ⟨0,by simp,by omega⟩
  · exact ⟨11,by simp,by omega⟩

lemma shifted {p q r : Point} (h : p.ap q r) :
    (copies <<< mirror r).testBit (key p + shift q) = true := by
  obtain ⟨i,hi,ex⟩ := carry h.1
  obtain ⟨j,hj,ey⟩ := carry h.2.1
  obtain ⟨k,hk,ez⟩ := carry h.2.2
  have hbits : ∀ a ∈ [0,11], ∀ b ∈ [0,11], ∀ c ∈ [0,11],
      copies.testBit (pos a b c) = true := by decide +kernel
  have eq : key p + shift q = mirror r + pos i j k := by
    unfold key shift mirror pos
    omega
  rw [eq,Nat.testBit_shiftLeft]
  simp [hbits i hi j hj k hk]

structure Marks where
  left : ℕ
  right : ℕ

def Marks.union (a b : Marks) : Marks := ⟨a.left ||| b.left,a.right ||| b.right⟩

def Marks.has (a : Marks) (p : Point) :=
  a.left.testBit (key p) = true ∧
  ∀ q r, r.ap q p → a.right.testBit (key r + shift q) = true

lemma Marks.include_left {p : Point} {a : Marks} (h : a.has p) (b : Marks) : (a.union b).has p :=
  ⟨by simp [union,h.1],fun q r e => by simp [union,h.2 q r e]⟩

lemma Marks.include_right {p : Point} {b : Marks} (a : Marks) (h : b.has p) : (a.union b).has p :=
  ⟨by simp [union,h.1],fun q r e => by simp [union,h.2 q r e]⟩

def mark : List Point → Marks
  | [] => ⟨0,0⟩
  | x :: xs => Marks.union ⟨2^key x,copies <<< mirror x⟩ (mark xs)

lemma mark_has {p : Point} {s : List Point} (h : p ∈ s) : (mark s).has p := by
  induction s with
  | nil => cases h
  | cons a s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Marks.include_left ⟨by simp, fun _ _ e => shifted e⟩ _
    · exact Marks.include_right _ (ih h)

def disjoint (a b : Marks) (q : Point) := (a.left &&& (b.right >>> shift q)) == 0

lemma overlap {a b : Marks} {p q r : Point} (ha : a.has p) (hb : b.has r) (h : p.ap q r) :
    disjoint a b q = false := by
  have ht := hb.2 q p h
  rw [Nat.add_comm] at ht
  apply Bool.eq_false_iff.mpr
  intro e
  have eq := beq_iff_eq.mp e
  have hn := congrArg (fun x : ℕ => x.testBit (key p)) eq
  simp [Nat.testBit_shiftRight,ha.1,ht] at hn

end Shannon.F11.Overlap
