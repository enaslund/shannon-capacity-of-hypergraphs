module

public import Shannon.Fixed.Parity
public import Shannon.Fixed.Partition
import Mathlib.Tactic.Abel

@[expose] public section

/-! # From even differences to labelled rows and columns

Use u for parity in the original group and t for parity in a fiber.
Two independent translations make the first endpoint and the
midpoint independent and uniform within their common fiber.
-/

namespace Shannon.Dyad
open Finset

def Safe {G : Type} [AddCommGroup G] (A : Finset G) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y → Even (x-y)

variable {q m n : ℕ} [NeZero q] [NeZero m]

def fiber (A : Finset (Space (q*2) n)) (u : Flags n) :=
  univ.filter (fun x => assemble u x ∈ A)

lemma Safe.same {A : Finset (Space (q*2) n)} (h : Safe A) {u v : Flags n} {x y z : Space q n}
    (hx : x ∈ fiber A u) (hy : y ∈ fiber A v) (hz : z ∈ fiber A u)
    (he : embed q u + x + z = embed q v + y + y) : v = u ∧ x+z = y+y := by
  have e := flag_even (h _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 _ (mem_filter.mp hz).2
    ((assemble_sum u v x y z).mpr he))
  rw [flag_assemble,flag_assemble] at e
  subst v
  exact ⟨rfl,add_left_cancel (by simpa only [add_assoc] using he :
    embed q u + (x+z) = embed q u + (y+y))⟩

namespace Row

abbrev H (m n : ℕ) := Space (m*2) n
abbrev Slot (m n : ℕ) := Index (Flags n) m n

def digit (a : Word m n) : H m n := fun i => ((a i).val : ZMod (m*2))

def X (α : H m n) (r : Slot m n) :=
  embed (m*2) r.1 + digit r.2 + digit r.2 + α

def Z (α γ : H m n) (r : Slot m n) :=
  -embed (m*2) r.1 + (digit r.2+1+γ) + (digit r.2+1+γ) - α

def Y (γ : H m n) (c : Slot m n) := γ - digit c.2

variable {a b c : Slot m n} {α γ : H m n}

omit [NeZero m] in
lemma pair (h : X α a + Z α γ b = Y γ c + Y γ c) :
    a.1 = b.1 ∧ ∀ i, m-1 ≤ (a.2 i).val+(b.2 i).val+(c.2 i).val := by
  have hu : embed (m*2) a.1 - embed (m*2) b.1 =
      -(digit a.2 + digit b.2 + digit c.2 + 1) + -(digit a.2 + digit b.2 + digit c.2 + 1) := by
    rw [← sub_eq_zero] at h ⊢
    convert h using 1
    unfold X Y Z; abel
  have he := flag_even (q := m) (x := embed (m*2) a.1) (y := embed (m*2) b.1) ⟨_,hu⟩
  rw [flag_embed,flag_embed] at he
  rw [he,sub_self,← neg_add,eq_comm,neg_eq_zero] at hu
  refine ⟨he,fun i => ?_⟩
  have hi : twiceNat m ((a.2 i).val+(b.2 i).val+(c.2 i).val+1) = twiceNat m 0 := by
    simpa [digit,twiceNat,two_mul] using congrFun hu i
  rw [twiceNat_eq,Nat.cast_zero,ZMod.natCast_eq_zero_iff] at hi
  have hh := Nat.le_of_dvd (by omega) hi
  omega

lemma test (α γ : H m n) {a b c : Slot m n} (ht : a.1 = b.1)
    (h : ∀ i, (a.2 i).val+(b.2 i).val+(c.2 i).val = m-1) :
    X α a + Z α γ b = Y γ c + Y γ c := by
  have hu : (digit a.2 + digit b.2 + digit c.2 + 1) +
      (digit a.2 + digit b.2 + digit c.2 + 1) = 0 := by
    funext i
    have hh : twiceNat m ((a.2 i).val+(b.2 i).val+(c.2 i).val+1) = twiceNat m 0 := by
      rw [twiceNat_eq,h,Nat.sub_add_cancel (NeZero.pos m),ZMod.natCast_self,Nat.cast_zero]
    simpa [digit,twiceNat,two_mul] using hh
  rw [← sub_eq_zero]
  convert hu using 1
  unfold X Y Z
  rw [ht]
  abel

variable {A : Finset (Space (m*2*2) n)}

def layout (h : Safe A) (α γ : H m n) : Partition (Flags n) m n where
  rows u := univ.filter fun a => X α a ∈ fiber A u
  cols u := univ.filter fun b => Z α γ b ∈ fiber A u
  mid := univ.filter fun c => Y γ c ∈ fiber A c.1
  X u a := embed (m*2) u + X α a
  Y _ b := Z α γ b
  Z c := -(embed (m*2) c.1 + Y γ c + Y γ c) - 1
  target u t e := by
    have g := test α γ (a := (t,read Triple.a e)) (b := (t,read Triple.b e))
      (c := (u,read Triple.c e)) rfl fun i => (draw (e i)).total
    rw [← add_sub_assoc,← sub_eq_add_neg,sub_eq_iff_eq_add,neg_add_cancel,sub_eq_zero,
      add_assoc,add_assoc,g]
  match_labels u a b c ha hb hc he := by
    rw [← add_sub_assoc,← sub_eq_add_neg,sub_eq_iff_eq_add,neg_add_cancel,sub_eq_zero] at he
    obtain ⟨e,g⟩ := h.same (mem_filter.mp ha).2 (mem_filter.mp hc).2 (mem_filter.mp hb).2 he
    exact ⟨(pair g).1,e,(pair g).2⟩

lemma kept (h : Safe A) (u t : Flags n) (e : Sample m n) :
    (layout h α γ).keeps u t e ↔
    let x := X α (t,read Triple.a e)
    let y := Y γ (u,read Triple.c e)
    x ∈ fiber A u ∧ y ∈ fiber A u ∧ y+y-x ∈ fiber A u := by
  have g := test α γ (a := (t,read Triple.a e)) (b := (t,read Triple.b e))
    (c := (u,read Triple.c e)) rfl fun i => (draw (e i)).total
  simp only [Partition.keeps,layout,mem_filter,mem_univ,true_and,← g,add_sub_cancel_left,
    and_comm]

end Row
end Shannon.Dyad
