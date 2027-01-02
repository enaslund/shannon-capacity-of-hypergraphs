module

public import Petals.Mask

/-!
# The two omitted sites of a marked source

Split nine sites into three groups of three. A source of type t omits
one site in each group other than t. Among h sources at a given
position, at most 3−h sites can be absent from the union if all types
are different. The mass inequality forces a repeated type.
-/

@[expose] public section
namespace Shannon.Petals.Four
open Mask Finset

abbrev Pair := Fin 2 → Fin 3

def site (t u : Fin 3) : Fin 10 := ⟨3*t.val + u.val, by omega⟩

def group (j : Fin 10) : Fin 3 := ⟨(j.val / 3) % 3, by omega⟩

@[simp] lemma group_site (t u : Fin 3) : group (site t u) = t := by
  ext
  simp only [group,site]
  omega

lemma site_inj (t : Fin 3) : Function.Injective (site t) := by
  intro a b h
  simp [site,Fin.ext_iff] at h
  exact Fin.ext h

def corner (t : Fin 3) (u : Pair) : Mask 10 :=
  (univ.image fun p => site (t.succAbove p) (u p))ᶜ

lemma miss {t : Fin 3} {u : Pair} {j : Fin 10} :
    j ∉ corner t u ↔ ∃ p, site (t.succAbove p) (u p) = j := by
  rw [corner, notMem_compl, mem_image]; simp only [mem_univ, true_and]

lemma group_miss {t : Fin 3} {u : Pair} {j : Fin 10} (h : j ∉ corner t u) :
    group j ≠ t := by
  obtain ⟨p,rfl⟩ := miss.mp h
  rw [group_site]
  exact Fin.succAbove_ne _ _

lemma group_inj {t : Fin 3} {u : Pair} {i j : Fin 10} (hi : i ∉ corner t u)
    (hj : j ∉ corner t u) (e : group i = group j) : i = j := by
  obtain ⟨a,rfl⟩ := miss.mp hi
  obtain ⟨b,rfl⟩ := miss.mp hj
  simp only [group_site, Fin.succAbove_right_inj] at e
  rw [e]

@[simp] lemma corner_card (t : Fin 3) (u : Pair) : (corner t u).card = 8 := by
  rw [corner, card_compl, card_image_of_injective,card_univ]
  · decide
  · intro i j e
    simpa using congrArg group e

/-- For a fixed type each of the two omitted sites has just three
options. In four rows a repeated omission forces a common omission. -/
lemma corner_code {t : Fin 3} {u : Fin 4 → Pair}
    (hw : Mask.Weak fun i => corner t (u i)) : ∀ i l, u i = u l := by
  intro i l
  funext p
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => u i p) (by decide)
  have h (d : Fin 4) : u d p = u a p := by
    apply site_inj (t.succAbove p)
    apply group_inj (t := t) (u := u d) (miss.mpr ⟨p,rfl⟩) _ (by simp)
    intro hd
    have h₁ := hw.cover ne (Mask.sub (fun j => corner t (u j)) d hd)
    rcases mem_union.mp h₁ with h'|h'
    · exact miss.mpr ⟨p,rfl⟩ h'
    · exact miss.mpr ⟨p,by rw [show u b p = u a p from e.symm]⟩ h'
  exact (h i).trans (h l).symm

lemma repeated_type {z : Fin 4 → Mask 10} (hw : Mask.Weak z)
    (H : Finset (Fin 4)) (hne : H.Nonempty) (t : Fin 4 → Fin 3) (u : Fin 4 → Pair)
    (hc : ∀ i ∈ H, z i = corner (t i) (u i))
    (ho : ∀ i ∉ H, (z i).card ≤ 5) :
    ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ t a = t b := by
  by_contra! bad
  have ht : (H.image t).card = H.card :=
    card_image_iff.mpr fun i hi j hj e => by by_contra h; exact bad i hi j hj h e
  let U := sites z
  have hmiss (i) (hi : i ∈ H) (j) (hj : j ∈ Uᶜ) : j ∉ corner (t i) (u i) := by
    rw [← hc i hi]
    exact fun h => mem_compl.mp hj (Mask.sub z i h)
  obtain ⟨i,hi⟩ := hne
  have hg : (Uᶜ.image group).card = Uᶜ.card :=
    card_image_iff.mpr fun _ ha _ hb => group_inj (hmiss i hi _ ha) (hmiss i hi _ hb)
  have hd : Disjoint (Uᶜ.image group) (H.image t) := by
    rw [disjoint_left]
    intro c hc' ht'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc'
    obtain ⟨a,ha,e⟩ := mem_image.mp ht'
    exact group_miss (hmiss a ha j hj) e.symm
  have h₁ := card_le_univ (Uᶜ.image group ∪ H.image t)
  rw [card_union_of_disjoint hd,hg,ht,card_compl,Fintype.card_fin,Fintype.card_fin] at h₁
  have h₂ := hw.total.trans (sum_le_sum (fun j _ =>
    show (z j).card ≤ 5 + if j ∈ H then 3 else 0 by
      split
      · next h => simp [hc j h]
      · next h => simpa using ho j h))
  rw [sum_add_distrib, sum_ite_mem,univ_inter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_univ,Fintype.card_fin] at h₂
  unfold U at h₁
  omega

end Shannon.Petals.Four
