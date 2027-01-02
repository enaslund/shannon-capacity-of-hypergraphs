module

public import Petals.Capacity
public import Mathlib.Data.Finset.Powerset

/-!
# Zero masks

Each bit is zero on its mask. On the union of the masks in a weak
tuple, at most one row omits any given site.
-/

@[expose] public section
namespace Shannon.Petals

abbrev Mask (n : ℕ) := Finset (Fin n)

/-- Once the first component of a family of dependent pairs is
constant, we can work in one fiber. -/
lemma same_fiber {ι α : Type} {β : α → Type} (a : ι) (x : ι → Σ t, β t)
    (he : ∀ i j, (x i).1 = (x j).1) :
    ∃ t, ∃ y : ι → β t, x = fun i => ⟨t,y i⟩ := by
  have h (i) : ∃ z : β (x a).1, x i = ⟨_,z⟩ := by
    rw [← he i a]
    exact ⟨_,rfl⟩
  choose y hy using h
  exact ⟨_,y,funext hy⟩

namespace Mask
open Finset
variable {k n r : ℕ} {x : Fin k → Mask n} {A : Finset (Mask n)}

def bit (z : Mask n) (j : Fin n) : Bool := decide (j ∉ z)

def Weak (x : Fin k → Mask n) : Prop := ∀ j, SF k fun i => bit (x i) j

def sites (x : Fin k → Mask n) := univ.biUnion x

lemma sub (x : Fin k → Mask n) (a : Fin k) : x a ⊆ sites x :=
  subset_biUnion_of_mem _ (mem_univ _)

lemma Weak.cover (hw : Weak x) {i l : Fin k} (ne : i ≠ l) :
    sites x ⊆ x i ∪ x l := by
  intro j hj
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hj
  rcases hw j with h|h|⟨b,h⟩
  · simpa [bit,ha] using h a
  · exact mem_union_left _ (by simpa [bit] using h i)
  by_cases e : i = b
  · exact mem_union_right _ (by simpa [bit,show l ≠ b by exact e ▸ ne.symm] using h l)
  · exact mem_union_left _ (by simpa [bit,e] using h i)

lemma Weak.repeat_eq (hw : Weak x) {i l : Fin k} (ne : i ≠ l) (h : x i = x l) :
    x i = sites x :=
  Subset.antisymm (sub x i) (by simpa [← h] using hw.cover ne)

/-- The same inequality applies to any partial selection of rows. -/
lemma Weak.mass (hw : Weak x) (I : Finset (Fin k)) :
    (I.card - 1)*(sites x).card ≤ ∑ i ∈ I, (x i).card := by
  have he (i) : (x i).card = ∑ j ∈ sites x, if j ∈ x i then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub x i)]
  simp_rw [he]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j hj
  have h : (I.filter fun i => j ∉ x i).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    by_contra ne
    exact (mem_union.mp (hw.cover ne hj)).elim (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← card_filter]
  have h' := card_filter_add_card_filter_not (s := I) (fun i => j ∈ x i)
  omega

lemma Weak.total (hw : Weak x) : (k-1)*(sites x).card ≤ ∑ i, (x i).card := by
  simpa using hw.mass univ

lemma Weak.uniform (hw : Weak x) (h : ∀ i, (x i).card = r)
    (ne : ∃ i l, x i ≠ x l) : Function.Injective x ∧ r < (sites x).card ∧
      (k-1)*(sites x).card ≤ k*r := by
  have lt : r < (sites x).card := by
    by_contra! h'
    have e (i) : x i = sites x :=
      eq_of_subset_of_card_le (sub x i) (by rw [h]; exact h')
    obtain ⟨i,l,ne⟩ := ne
    exact ne ((e i).trans (e l).symm)
  refine ⟨?_,lt,by simpa [h] using hw.total⟩
  intro i l he
  by_contra hne
  exact lt.ne ((h i).symm.trans (congrArg card (hw.repeat_eq hne he)))

/-- One letter of a signed alphabet. -/
structure Layer (k n r : ℕ) (A : Finset (Mask n)) : Prop where
  size : ∀ z ∈ A, z.card = r
  code : ∀ x : Fin k → Mask n, (∀ i, x i ∈ A) → Weak x → ∀ i l, x i = x l

lemma Layer.small (h : ∀ z ∈ A, z.card = r) (hc : A.card < k) : Layer k n r A := by
  refine ⟨h, ?_⟩
  intro x hx hw
  by_contra! ne
  have hi := (hw.uniform (fun i => h _ (hx i)) ne).1
  have sub : univ.image x ⊆ A := image_subset_iff.mpr fun i _ => hx i
  have hh := card_le_card sub
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hh
  exact hc.not_ge hh

/-- A nonconstant tuple from a layer of weight r < 2(k−1) fits inside
an (r+1)-set. Checking the upper shadow therefore suffices. -/
lemma Layer.of_shadow (h : ∀ z ∈ A, z.card = r) (hr : r < 2*(k-1))
    (hc : ∀ U : Mask n, U.card = r+1 → (A.filter (· ⊆ U)).card < k) :
    Layer k n r A := by
  refine ⟨h, ?_⟩
  intro x hx hw
  by_contra! ne
  obtain ⟨hi,lt,he⟩ := hw.uniform (fun i => h _ (hx i)) ne
  have ht : (sites x).card = r+1 := by
    by_contra hh
    have hh' := (Nat.mul_le_mul_left (k-1) (show r+2 ≤ (sites x).card by omega)).trans he
    rw [Nat.mul_add,Nat.sub_mul,one_mul] at hh'
    omega
  have sub' : univ.image x ⊆ A.filter (· ⊆ sites x) :=
    image_subset_iff.mpr fun i _ => mem_filter.mpr ⟨hx i,sub x i⟩
  have hh := card_le_card sub'
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hh
  exact (hc _ ht).not_ge hh

def full (n r : ℕ) : Finset (Mask n) := univ.powersetCard r

@[simp] lemma full_card (n r : ℕ) : (full n r).card = n.choose r := by
  simp [full]

@[simp] lemma mem_full {z : Mask n} : z ∈ full n r ↔ z.card = r := by
  simp [full]

lemma full_layer (n : ℕ) (hr : r < k-1) : Layer k n r (full n r) := by
  refine ⟨fun _ hz => mem_full.mp hz, ?_⟩
  intro x hx hw
  by_contra! ne
  obtain ⟨_,lt,he⟩ := hw.uniform (fun i => mem_full.mp (hx i)) ne
  have hh := (Nat.mul_le_mul_left (k-1) lt).trans he
  rw [Nat.mul_succ,Nat.sub_mul,one_mul] at hh
  omega

end Mask
end Shannon.Petals
