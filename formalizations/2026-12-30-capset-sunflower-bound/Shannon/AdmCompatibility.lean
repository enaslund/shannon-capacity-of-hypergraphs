module

public import Shannon.AdmArena
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Checking a quotient by pairs of cells

For a pair of letters, store the possible third letters in one natural
number, one bit per letter. A product alphabet uses consecutive blocks
of bits for its first factor. The verifier only needs the implication
from allowed triples to set bits.
-/

namespace Shannon.Adm.Partition
open Tensor Region

def gather {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::l => f x ||| gather f l

lemma gathered {α : Type} {f : α → ℕ} {l : List α} {x : α} {i : ℕ}
    (hx : x ∈ l) (h : (f x).testBit i = true) : (gather f l).testBit i = true := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [gather,Nat.testBit_or,Bool.or_eq_true_iff]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .inl h
    · exact .inr (ih hx)

variable {ι : Type} {H : Weak ι}

/-- It suffices to test label triples in nondecreasing order if both
relations are invariant under the two adjacent transpositions. -/
class Symmetric (H : Weak ι) : Prop where
  swap : ∀ {x y z}, H x y z → H y x z ∧ H x z y

instance : Symmetric (Ak 2) := ⟨by unfold Ak; decide⟩
instance : Symmetric S2 := ⟨by unfold S2; decide⟩
instance : Symmetric evenRel := ⟨by decide⟩
instance (s : Bool) : Symmetric (split s) := by
  cases s <;> constructor <;> unfold split S2 <;> decide

instance {κ : Type} {J : Weak κ} [Symmetric H] [Symmetric J] : Symmetric (together H J) where
  swap h :=
    let a := Symmetric.swap (H := H) h.1
    let b := Symmetric.swap (H := J) h.2
    ⟨⟨a.1,b.1⟩,⟨a.2,b.2⟩⟩

class Compat (H : Weak ι) where
  width : ℕ
  index : ι → ℕ
  allow : ι → ι → ℕ
  hit : ∀ i j k, H i j k → (allow i j).testBit (index k) = true

namespace Compat
variable {n : ℕ} (R : Weak (Fin n)) [∀ i j k, Decidable (R i j k)]

def candidates (i j : Fin n) := (List.finRange n).filter (fun k => decide (R i j k))

lemma present {i j k : Fin n} (h : R i j k) : k ∈ candidates R i j :=
  List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩

instance finite : Compat R where
  width := n
  index := Fin.val
  allow i j := gather (fun k => 2^k.val) (candidates R i j)
  hit _ _ _ h := gathered (present R h) (by rw [Nat.testBit_two_pow]; simp)

instance pair [A : Compat H] : Compat (together R H) where
  width := n * A.width
  index k := k.1.val * A.width + A.index k.2
  allow i j := gather (fun k => A.allow i.2 j.2 <<< (k.val * A.width)) (candidates R i.1 j.1)
  hit i j k h := by
    apply gathered (present R h.1)
    simp [Nat.testBit_shiftLeft,A.hit _ _ _ h.2]

variable [A : Compat H]

def joins (s t : List ι) := gather (fun x => gather (A.allow x) t) s
def marked (s : List ι) := gather (fun x => 2^(A.index x)) s

def check (H : Weak ι) [A : Compat H] (s : Fin n → List ι) :=
  decide (∀ i j k, i ≤ j → j ≤ k →
    R i j k ∨ joins (H := H) (s i) (s j) &&& marked (H := H) (s k) = 0)

theorem sound [Symmetric R] [Symmetric H] {s : Fin n → List ι} (h : check R H s = true) :
    Checks H R s := by
  let P (i j k) := ∀ x ∈ s i, ∀ y ∈ s j, ∀ z ∈ s k, H x y z → R i j k
  have first {i j k} (e : P i j k) : P j i k := fun x hx y hy z hz a =>
    (Symmetric.swap (e y hy x hx z hz (Symmetric.swap a).1)).1
  have last {i j k} (e : P i j k) : P i k j := fun x hx y hy z hz a =>
    (Symmetric.swap (e x hx z hz y hy (Symmetric.swap a).2)).2
  have sorted {i j k} (f : i ≤ j) (g : j ≤ k) : P i j k := by
    intro x hx y hy z hz e
    rcases of_decide_eq_true h i j k f g with a|a
    · exact a
    have p : (joins (H := H) (s i) (s j)).testBit (A.index z) = true :=
      gathered hx (gathered hy (A.hit _ _ _ e))
    have q : (marked (H := H) (s k)).testBit (A.index z) = true :=
      gathered hz (by rw [Nat.testBit_two_pow]; simp)
    have u := congrArg (fun a : ℕ => a.testBit (A.index z)) a
    simp [Nat.testBit_and,p,q] at u
  have insert {i j k} (f : i ≤ j) : P i j k := by
    rcases le_total j k with g|g
    · exact sorted f g
    rcases le_total i k with e|e
    · exact last (sorted e g)
    · exact last (first (sorted e f))
  intro i j k
  exact (le_total i j).elim insert (fun f => first (insert f))

end Compat

namespace Tree
variable (S : ℕ → List ι) (H : Weak ι) [Compat H]

def quick : Tree → Bool
  | leaf _ => true
  | pair s _ a b => quick a && quick b &&
    Compat.check (split s) H ![a.labels S,b.labels S]
  | tri _ a b c => quick a && quick b && quick c &&
    Compat.check (Ak 2) H ![a.labels S,b.labels S,c.labels S]
  | quad _ a b c d => quick a && quick b && quick c && quick d &&
    Compat.check evenRel H ![a.labels S,b.labels S,c.labels S,d.labels S]

theorem checked [Symmetric H] [∀ i j k, Decidable (H i j k)] {t : Tree}
    (h : t.quick S H = true) : t.check S H = true := by
  induction t with
  | leaf i => rfl
  | pair s i a b ha hb =>
    simp only [quick,Bool.and_eq_true] at h
    simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨ha h.1.1,hb h.1.2⟩,Compat.sound _ h.2⟩
  | tri i a b c ha hb hc =>
    simp only [quick,Bool.and_eq_true] at h
    simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨ha h.1.1.1,hb h.1.1.2⟩,hc h.1.2⟩,Compat.sound _ h.2⟩
  | quad i a b c d ha hb hc hd =>
    simp only [quick,Bool.and_eq_true] at h
    simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨ha h.1.1.1.1,hb h.1.1.1.2⟩,hc h.1.1.2⟩,hd h.1.2⟩,Compat.sound _ h.2⟩

end Tree
end Shannon.Adm.Partition
