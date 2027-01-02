module

public import F5Four.Block

/-! # Marks, their keys, and sparse cubic steps -/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset

/-- A witness for the tags and normalized input in a block. Tests
at the marked site use mode m. All other sites use mode zero. -/
structure Marked (z : Block) (P : Tags) where
  i : Site
  a : F
  m : Mode
  ne : a ≠ 0
  at_i : z.e i = P i + a
  off : ∀ k, k ≠ i → z.e k = P k
  input : z.b = stamp (P i) a m
  allowed : ∀ k, k ≠ i → (a, m) ∈ options (P i) (P k)

def cut (P : Tags) (i j : Site) : Tags :=
  fun k => if k = i ∨ k = j then 0 else P k

namespace Marked
variable {z : Block} {P : Tags} (A : Marked z P)

def mode (k : Site) : Mode := if k = A.i then A.m else 0
def jump (k : Site) : F := if k = A.i then A.a else 0

lemma tag_eq (k : Site) : z.e k = P k + A.jump k := by
  by_cases h : k = A.i
  · subst k; simpa [jump] using A.at_i
  simp [jump, h, A.off k h]

lemma key_sq : z.key^2 = A.a^2 := by
  rw [Block.key, twist_sq, A.input, stamp_sq]

include A in
lemma key_ne : z.key ≠ 0 := by
  intro h
  have s := A.key_sq
  rw [h, zero_pow (by decide : 2 ≠ 0)] at s
  exact A.ne (eq_zero_of_pow_eq_zero s.symm)

lemma key_eq : z.key = A.a * phase A.m * ∏ k, chi (P k) A.a := by
  have r : (∏ k ∈ univ.erase A.i, chi (z.e k) A.a) = ∏ k ∈ univ.erase A.i, chi (P k) A.a :=
    prod_congr rfl fun k hk => by rw [A.off k (mem_erase.mp hk).1]
  have sqv := (twist_sq z.e z.b).symm.trans A.key_sq
  have q : (∏ k, chi (z.e k) z.b) = ∏ k, chi (z.e k) A.a :=
    prod_congr rfl fun _ _ => chi_congr _ sqv
  rw [Block.key, twist, q, A.input, ← mul_prod_erase _ _ (mem_univ A.i), r,
    ← mul_prod_erase univ (fun k => chi (P k) A.a) (mem_univ A.i), A.at_i, stamp]
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (chi _ _) (chi _ _), ← sq (chi _ _), chi_sq, mul_one]

/-- Restricting to two sites changes the key by a common involution. -/
def restrict (i j : Site) : Local.Mark :=
  ⟨localKey (P i) (P j) A.a A.m, z.e i, z.e j, A.mode i, A.mode j⟩

lemma mem {i j : Site} (g : i ≠ j) (h : A.i = i ∨ A.i = j) :
    A.restrict i j ∈ Local.marks (P i) (P j) := by
  rw [Local.marks, List.mem_append]
  rcases h with h|h
  · subst i
    left
    exact List.mem_map.mpr ⟨_, A.allowed j g.symm, by
      simp [restrict, mode, A.at_i, A.off j g.symm, g.symm, Local.atLeft]⟩
  subst j
  right
  exact List.mem_map.mpr ⟨_, A.allowed i g, by
    simp [restrict, mode, A.at_i, A.off i g, g, Local.atRight]⟩

lemma trim {i j : Site} (g : i ≠ j) :
    z.key = twist (cut P i j) (A.restrict i j).key := by
  have sq : (A.restrict i j).key ^ 2 = A.a ^ 2 := by
    simp [restrict, localKey, mul_pow, chi_sq, phase_sq]
  have t : (∏ k, chi (cut P i j k) (A.restrict i j).key) =
      ∏ k ∈ univ \ {i, j}, chi (P k) A.a := by
    rw [← prod_subset (subset_univ (univ \ {i, j})) (by
      intro k _ hk
      have : k = i ∨ k = j := by simpa only [mem_sdiff, mem_univ, true_and, not_not,
        mem_insert, mem_singleton] using hk
      simp [cut, this, chi])]
    apply prod_congr rfl
    intro k hk
    simp at hk
    rw [cut, ite_eq_right (by simpa using hk), chi_congr _ sq]
  rw [A.key_eq, twist, t, ← prod_sdiff (subset_univ ({i, j} : Finset Site)), prod_pair g]
  change _ = localKey _ _ _ _ * _
  unfold localKey
  ring

end Marked

variable {a b c d : Block} {P T : Tags}
    (l : Frame a b c d) (A : Marked a P) (B : Marked b T) (G : Marked c P) (D : Marked d T)

lemma jumps (i : Site) :
    third (a.e i) (b.e i) (c.e i) (d.e i) = third (A.jump i) (B.jump i) (G.jump i) (D.jump i) := by
  rw [A.tag_eq, B.tag_eq, G.tag_eq, D.tag_eq, third, third]
  ring

private lemma distinct {i j k t : Site} (h : #{i, j, k, t} = 4) :
    i ≠ j ∧ i ≠ k ∧ i ≠ t ∧ j ≠ k ∧ j ≠ t ∧ k ≠ t := by
  have e : i ∉ ({j, k, t} : Finset Site) := by
    intro f
    rw [insert_eq_of_mem f] at h
    exact (by decide : ¬ 4 ≤ 3) (h ▸ (card_le_three (a := j) (b := k) (c := t)))
  rw [card_insert_of_notMem e] at h
  have g : j ∉ ({k, t} : Finset Site) := by
    intro f
    rw [insert_eq_of_mem f] at h
    have := card_le_two (a := k) (b := t)
    omega
  rw [card_insert_of_notMem g] at h
  have z : k ≠ t := by rintro rfl; simp at h
  simp at e g
  exact ⟨e.1, e.2.1, e.2.2, g.1, g.2, z⟩

include l A B G D in
lemma cubic_cases : b.x - a.x = 0 ∨ Ordered a b c d := by
  have h (i : Site) (hi : i ∉ ({A.i, B.i, G.i, D.i} : Finset Site)) :
      extendX (b.x - a.x) i = 0 := by
    simp at hi
    have q := l.cubic i
    rw [jumps A B G D] at q
    simpa [Marked.jump, hi, third, C_zero] using q
  rcases sparse _ _ card_le_four h with hx|⟨s, e⟩
  · exact .inl hx
  right
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := distinct s
  have eqs (i j) (hi : i ∈ ({A.i, B.i, G.i, D.i} : Finset Site))
      (hj : j ∈ ({A.i, B.i, G.i, D.i} : Finset Site)) :=
    e i hi j hj
  have q (i : Site) : C (extendX (b.x - a.x) i) =
      -third (A.jump i) (B.jump i) (G.jump i) (D.jump i) := by
    rw [← jumps A B G D]; exact add_eq_zero_iff_eq_neg.mp (l.cubic i)
  have x := eqs A.i G.i (by simp) (by simp)
  have y := eqs B.i D.i (by simp) (by simp)
  have z := eqs A.i B.i (by simp) (by simp)
  simp only [q] at x y z
  simp [Marked.jump, ab, ac, ad, bc, bd, cd, ab.symm, ac.symm, ad.symm, bc.symm, bd.symm,
    cd.symm, third, mul_pow] at x y z
  unfold Ordered Aligned
  rw [A.key_sq, B.key_sq, G.key_sq, D.key_sq]
  refine ⟨x, y.resolve_right (by decide), fun f => False.elim ?_⟩
  rw [f, ← one_mul (B.a ^ 2)] at z
  exact (by decide : (1 : F) ≠ 3^2) (mul_right_cancel₀ (pow_ne_zero 2 B.ne) (by simpa using z))

end Shannon.Four
