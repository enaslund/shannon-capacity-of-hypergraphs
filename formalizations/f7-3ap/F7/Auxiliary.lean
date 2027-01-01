module

public import F7.Plan

/-!
# The auxiliary factor of a switch

For a single match take a tail term. In the other matches combine a
pending parameter with a fresh digit. Entry 0 of each table is a line
with five points, so it returns one parameter.
-/

@[expose] public section
namespace Shannon.Seven
open Market E

def tailPay (i : ℕ) :=
  let (t,s) := tailInfo i
  if s = 0 then var t.j * digits t.p.length
  else var 15 * var t.j * digits t.p.tail.length

private lemma affine {a b c d s : F} (hs : s ≠ 0)
    (h : P73 (d+s*a) (d+s*b) (d+s*c)) : P73 a b c := by
  unfold P73 at *
  apply mul_left_cancel₀ hs
  linear_combination h

private lemma tail_line (t : Atom) {s : F} (hs : s ≠ 0) (hc : t.c ≠ 0) (hj : t.j < 12) :
    Pays (var 15 * var t.j * digits t.p.tail.length)
      (band ((List.range 5).map (fun (r : ℕ) => vary t s r))) := by
  intro M _ X _
  rw [eval_mul, eval_digits, eval_mul, eval_var, eval_var, price_state hj, price_param,
    ← M.product]
  refine M.map (fun p : Word × Word => (vary t s (p.1.headD 0)).put p.2) _ ?_ ?_ ?_
  · rintro ⟨u,v⟩ ⟨⟨i,hi,rfl⟩, hv⟩
    exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, v, hv, rfl⟩
  · rintro ⟨_,x⟩ ⟨⟨i,_,rfl⟩,_⟩ ⟨_,y⟩ ⟨⟨j,_,rfl⟩,_⟩ ⟨_,z⟩ ⟨⟨k,_,rfl⟩,_⟩ h
    exact ⟨⟨affine hs h.1, trivial⟩, Signed.cancel hc (ap_suffix t.p.tail h.2)⟩
  · rintro ⟨_,x⟩ ⟨⟨_,_,rfl⟩,_⟩
    simp [Atom.size, vary]
    omega

lemma tail_price {i : ℕ} (hi : i ∈ tailIds) : Pays (tailPay i) (band (tailAtoms i)) := by
  have ok : tailIds.all fun i =>
      decide ((tailInfo i).1.c ≠ 0 ∧ (tailInfo i).1.j < 12) := by decide +kernel
  obtain ⟨hc, hj⟩ := of_decide_eq_true (List.all_eq_true.mp ok _ hi)
  simp only [tailPay, tailAtoms]
  split
  · rw [band_one]
    exact pays_cell hc hj
  next h => exact tail_line _ h hc hj

namespace Table

/-- (r,z) for the first point of each block. Only block 0 has further points. -/
def bases : Bool → List (ℕ × ℕ)
  | false => [(1,0), (0,2), (0,3), (0,4), (0,5), (2,0), (2,1), (2,3),
              (2,5), (3,0), (3,2), (3,3), (3,5), (4,0), (4,2), (4,4)]
  | true =>  [(1,1), (0,3), (0,4), (0,5), (0,6), (2,1), (2,2), (2,4),
              (2,6), (3,1), (3,3), (3,4), (3,6), (4,1), (4,3), (4,6)]

def base (b : Bool) (j : ℕ) := (bases b)[j]?.getD (0,0)
def points (b : Bool) (j : ℕ) : List (ℕ × ℕ) :=
  if j = 0 then (List.range 5).map fun r => (1, b.toNat + r)
  else [base b j]

def word (p : ℕ × ℕ) : Word := [↑p.1, ↑p.2]

def cell (b : Bool) (j : ℕ) : Set Word := {x | ∃ p ∈ points b j, x = word p}
def board : Set Word := {x | ∃ i : ℕ, i < 5 ∧ ∃ z : F, x = [↑i,z]}
def pay (j : ℕ) := if j = 0 then var 15 * digits 1 else digits 2

lemma inside {b : Bool} {j : ℕ} (hj : j < 16) : cell b j ⊆ board := by
  have h : ∀ u, (List.range 16).all (fun i => (points u i).all (fun p => decide (p.1 < 5))) =
      true := by decide +kernel
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.1, of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (h b) _ (List.mem_range.mpr hj)) _ hp), ↑p.2, rfl⟩

lemma upper (M : Market) : M.price board ≤ M.price parameters := by
  let g (w : Word) := (w.take 1, w.tail.headD 0)
  have h : M.price board * δ ^ 0 ≤ M.price (parameters ×ˢ (Set.univ : Set F)) := by
    apply M.map g
    · rintro _ ⟨i, hi, z, rfl⟩
      exact ⟨⟨i,hi,rfl⟩, Set.mem_univ _⟩
    · rintro _ ⟨_,_,_,rfl⟩ _ ⟨_,_,_,rfl⟩ _ ⟨_,_,_,rfl⟩ e
      exact ⟨e.1.1, e.2, trivial⟩
    · rintro _ ⟨_,_,_,rfl⟩
      rfl
  rw [pow_zero, mul_one, M.product] at h
  exact h.trans (mul_le_of_le_one_right (M.nonneg _) M.letter.le)

lemma price (b : Bool) (j : ℕ) : Pays (pay j) (cell b j) := by
  intro M _ X _
  by_cases hj : j = 0
  swap
  · rw [pay, ite_eq_right hj, eval_digits]
    refine le_trans (le_of_eq (M.singleton (word (base b j))).symm) (M.mono ?_)
    exact Set.singleton_subset_iff.mpr ⟨_, by simp [points, hj], rfl⟩
  subst j
  change M.price parameters * δ ^ 1 ≤ _
  apply M.map (fun w : Word => [1, (b.toNat : F) + w.headD 0])
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, by simp [word]⟩
  · rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ _ ⟨k,_,rfl⟩ p
    have t : P73 (b.toNat + (i : F)) (b.toNat + (j : F)) (b.toNat + (k : F)) := p.2.1
    refine ⟨?_, trivial⟩
    unfold P73 at *
    linear_combination t
  · rintro _ ⟨_,_,rfl⟩
    rfl

end Table
end Shannon.Seven
