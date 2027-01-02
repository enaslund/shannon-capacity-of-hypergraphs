module

public import Petals.Mask

/-!
# Checking lists of integer masks

For each listed mask try adding one site and count the masks contained
in the result. This checks all nonempty upper shadows.
-/

@[expose] public section
namespace Shannon.Petals.Mask
open Finset

def unpack (n a : ℕ) : Mask n := univ.filter fun j => a.testBit j.val

def pack (n : ℕ) (L : List ℕ) : Finset (Mask n) := L.toFinset.image (unpack n)

def valid (n r : ℕ) (L : List ℕ) : Bool :=
  L.all fun a => a < 2^n && (List.range n).countP a.testBit == r

def shadows (k n : ℕ) (L : List ℕ) : Bool :=
  L.all fun a => (List.range n).all fun j =>
    L.countP (fun b => b &&& (a ||| 2^j) == b) < k

variable {n k r a b : ℕ} {L M : List ℕ}

@[simp] lemma mem_unpack {j : Fin n} : j ∈ unpack n a ↔ a.testBit j.val := by simp [unpack]

@[simp] lemma mem_pack {z : Mask n} : z ∈ pack n L ↔ ∃ a ∈ L, unpack n a = z := by
  simp [pack]

lemma unpack_card (n a : ℕ) : (unpack n a).card = (List.range n).countP a.testBit := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range,
    card_filter, unpack, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if a.testBit i then 1 else 0) _

private lemma eq_low {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) (h : unpack n a = unpack n b) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · have he : (⟨j,hj⟩ : Fin n) ∈ unpack n a ↔ (⟨j,hj⟩ : Fin n) ∈ unpack n b := by rw [h]
    exact Bool.eq_iff_iff.mpr (by simpa using he)
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow (ha.trans_le h'), Nat.testBit_lt_two_pow (hb.trans_le h')]

private lemma below (hb : b < 2^n) (h : unpack n b ⊆ unpack n a) : b &&& a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases e : b.testBit j with
  | false => simp
  | true =>
    have hj : j < n := by
      by_contra! h'
      have h₀ := Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) h'))
      simp [e] at h₀
    have h' := h (mem_unpack.mpr (show b.testBit (⟨j,hj⟩ : Fin n).val from e))
    simpa using h'

private lemma add_site (a : ℕ) (j : Fin n) : unpack n (a ||| 2^j.val) = insert j (unpack n a) := by
  ext i
  simp only [mem_unpack, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, mem_insert, Fin.ext_iff]
  rw [or_comm, eq_comm (a := j.val)]

lemma valid_iff : valid n r L ↔ ∀ a ∈ L, a < 2^n ∧ (unpack n a).card = r := by
  simp [valid, List.all_eq_true, unpack_card]

lemma pack_card (h : valid n r L) (hd : L.Nodup) : (pack n L).card = L.length := by
  rw [pack, ← List.toFinset_card_of_nodup hd, card_image_iff]
  exact fun _ ha _ hb => eq_low (valid_iff.mp h _ (List.mem_toFinset.mp ha)).1
    (valid_iff.mp h _ (List.mem_toFinset.mp hb)).1

lemma pack_size (h : valid n r L) : ∀ z ∈ pack n L, z.card = r := by
  simp only [mem_pack]
  rintro _ ⟨a,ha,rfl⟩
  exact (valid_iff.mp h a ha).2

lemma pack_disjoint (h : valid n r L) (g : valid n r M)
    (e : L.all fun a => !(M.contains a)) : Disjoint (pack n L) (pack n M) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨a,ha,rfl⟩ := mem_pack.mp hz
  obtain ⟨b,hb,h'⟩ := mem_pack.mp hz'
  obtain rfl := eq_low (valid_iff.mp g _ hb).1 (valid_iff.mp h _ ha).1 h'
  simpa [List.contains_iff_mem,hb] using List.all_eq_true.mp e _ ha

lemma pack_layer (hr : r < 2*(k-1)) (h : valid n r L) (hc : shadows k n L) :
    Layer k n r (pack n L) := by
  apply Layer.of_shadow (pack_size h) hr
  intro U hU
  let A := (pack n L).filter (· ⊆ U)
  obtain e|e := A.eq_empty_or_nonempty
  · change A.card < k
    rw [e,card_empty]; omega
  obtain ⟨z,hz⟩ := e
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨j,_,rfl⟩ := exists_eq_insert_iff.mpr ⟨h₂,by rw [pack_size h z h₁,hU]⟩
  obtain ⟨a,ha,rfl⟩ := mem_pack.mp h₁
  let C := a ||| 2^j.val
  let p := fun b => b &&& C == b
  have bound : (L.filter p).length < k := by
    rw [← List.countP_eq_length_filter]
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp hc a ha) _ (List.mem_range.mpr j.isLt))
  have sub : A ⊆ (L.filter p).toFinset.image (unpack n) := by
    intro z hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_pack.mp hz
    refine mem_image.mpr ⟨b,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hb,?_⟩),rfl⟩
    exact beq_iff_eq.mpr (below (valid_iff.mp h _ hb).1 (by unfold C; rw [add_site]; exact hs))
  exact lt_of_le_of_lt ((card_le_card sub).trans (card_image_le.trans (List.toFinset_card_le _))) bound

end Shannon.Petals.Mask
