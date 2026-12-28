module

public import Shannon.FlowerGrade
public import Mathlib.Data.Nat.BitIndices

@[expose] public section

/-!
# A common carrier for every subset of positions

Assignments use four slots at each position, repeating letters on a
smaller alphabet. A subset of positions controls both the reading
relation and the product of weights. Prices can therefore be carried
between different orders by inserting one position at a time.
-/

namespace Shannon.Flower.Wide
open Tensor Region Adm.Partition

variable {b : Book} {M : Panel b} {α : Type} {D : Host α}
  {p r : α → Prop} {a : Quote}

/-- A price is attainable inside the specified part of a carrier. -/
def Paid (M : Panel b) (D : Host α) (p : α → Prop) (a : Quote) :=
  ∃ x, Can M.V D p x ∧ M.L a x

lemma Paid.empty : Paid M D p .idle := ⟨0,Can.zero,M.zero⟩

lemma Paid.weaken (h : Paid M D p a) (j : ∀ x, p x → r x) : Paid M D r a := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨v,hv.weaken j,e⟩

namespace Parity

abbrev Area := Finset ℕ
abbrev Word := ℕ → Fin 4

def bits (m : ℕ) := m.bitIndices.toFinset

@[simp] lemma bits_zero : bits 0 = ∅ := by simp [bits]
@[simp] lemma bits_add (m i : ℕ) : bits (m ||| 2^i) = insert i (bits m) := by
  ext j
  simp only [bits,List.mem_toFinset,Nat.mem_bitIndices,Nat.testBit_or,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq,Finset.mem_insert]
  rw [or_comm,eq_comm (a := i)]

lemma fresh {m i : ℕ} (h : m.testBit i = false) : i ∉ bits m := by simp [bits,h]

structure Item where
  kind : Kind
  value : Fin 4 → Quote
  pay : Quote

abbrev Table := ℕ → Item

def grade (q : Table) (s : Area) (x : Word) : Grade :=
  s.fold join vacant (fun i => stamp (q i).kind (mark i) (x i))

variable {q : Table} {s : Area} {i : ℕ}

@[simp] lemma grade_empty (q : Table) (x : Word) : grade q ∅ x = vacant := by simp [grade]

lemma grade_insert (hi : i ∉ s) (q : Table) (x : Word) :
    grade q (insert i s) x =
    join (stamp (q i).kind (mark i) (x i)) (grade q s x) :=
  Finset.fold_insert hi

lemma grade_away (hi : i ∉ s) (q : Table) (x : Word) : away (mark i) (grade q s x) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [grade_empty]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | @insert j s hj ih =>
    simp only [Finset.mem_insert,not_or] at hi
    rw [grade_insert hj]
    exact join_away (stamp_away (Ne.symm hi.1) _ _) (ih hi.2)

/-- A realization of the table, including the prices paid for the
whole positions and estimates of their reciprocals. -/
structure World (M : Panel b) (q : Table) where
  w : ℕ → Fin 4 → ℝ
  price : ℕ → ℝ
  letter : ∀ i j, M.L ((q i).value j) (w i j)
  tail : ∀ i, (q i).kind = .bin → w i 1 = 1
  pn : ∀ i, 0 < price i
  refund : ∀ i, M.L (q i).pay (price i)⁻¹
  cost : ∀ i, Costs M.V (⟨rel (q i).kind,w i⟩ : Host (Fin 4)) (price i)

namespace World
variable (H : World M q)

noncomputable def board (s : Area) : Host Word :=
  ⟨fun x y z => ∀ j ∈ s, rel (q j).kind (x j) (y j) (z j),fun x => ∏ j ∈ s, H.w j (x j)⟩

theorem budget (s : Area) : Costs M.V (H.board s) (∏ j ∈ s, H.price j) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Binary.atom 1 zero_lt_one,by simp [Binary.atom_price],
      fun _ => (),fun _ _ _ _ _ h => False.elim (Finset.notMem_empty _ h),
      fun _ => by simp [board,Binary.atom,Weighted.atom]⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine ((H.cost i).cross ih).map (fun x => (x i,x)) ?_ ?_
    · intro x y z h j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h.1
      · exact h.2 j hj
    · intro x
      exact (Finset.prod_insert (f := fun j => H.w j (x j)) hi).symm

lemma related {x y z : Word} (h : (H.board s).H x y z) (hx : grade q s x = vacant) :
    same (grade q s y) (grade q s z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | @insert j s hj ih =>
    rw [grade_insert hj] at hx
    obtain ⟨e,f⟩ := join_eq _ _ hx
    rw [grade_insert hj,grade_insert hj]
    exact join_same (through _ _ _ _ _ e (h j (Finset.mem_insert_self _ _)))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) f)

lemma rot {x y z : Word} (h : (H.board s).H x y z) : (H.board s).H y z x :=
  fun i hi => (symmetric _ _ _ _ (h i hi)).1

/-- An extra letter immediately before a priced set of words. -/
lemma can_put (hi : i ∉ s) {v : ℝ} {p : Word → Prop} {r : Word → Prop} {x : Fin 4}
    (h : Can M.V (H.board s) p v)
    (e : ∀ y, p y → r (Function.update y i x)) :
    Can M.V (H.board (insert i s)) r (H.w i x * v) := by
  let D := (⟨rel (q i).kind,H.w i⟩ : Host (Fin 4))
  have g : Can M.V D (· = x) (H.w i x) := Can.point rfl (H.letter i x).nonneg rfl
  refine (cross_can (r := fun z => z.1 = x ∧ p z.2) g h
    (fun _ _ h k => ⟨h,k⟩)).embed (fun z => Function.update z.2 i z.1) ?_ ?_ ?_
  · rintro ⟨j,y⟩ ⟨rfl,hy⟩
    exact e y hy
  · intro u v w _ _ _ h
    constructor
    · simpa only [Function.update_self] using h i (Finset.mem_insert_self _ _)
    · intro j hj
      have ne : j ≠ i := ne_of_mem_of_not_mem hj hi
      simpa only [Function.update_of_ne ne] using h j (Finset.mem_insert_of_mem hj)
  · intro u _
    change (∏ j ∈ insert i s, H.w j (Function.update u.2 i u.1 j)) =
      H.w i u.1 * ∏ j ∈ s, H.w j (u.2 j)
    rw [Finset.prod_insert hi,Function.update_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl (fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]))

lemma put (hi : i ∉ s) {p : Word → Prop} {r : Word → Prop} {x : Fin 4}
    (h : Paid M (H.board s) p a)
    (e : ∀ y, p y → r (Function.update y i x)) :
    Paid M (H.board (insert i s)) r ((q i).value x * a) := by
  obtain ⟨v,hv,hq⟩ := h
  exact ⟨_,H.can_put hi hv e,(H.letter i x).mul hq⟩

lemma keep (hi : i ∉ s) (hb : (q i).kind = .bin) {p : Word → Prop} {r : Word → Prop}
    (h : Paid M (H.board s) p a)
    (e : ∀ y, p y → r (Function.update y i (1 : Fin 4))) :
    Paid M (H.board (insert i s)) r a := by
  obtain ⟨v,hv,hq⟩ := h
  have w := H.can_put hi hv e
  rw [H.tail i hb,one_mul] at w
  exact ⟨_,w,hq⟩

end World

lemma grade_update (hi : i ∉ s) (q : Table) (x : Word) (u : Fin 4) :
    grade q s (Function.update x i u) = grade q s x :=
  Finset.fold_congr fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

end Parity
end Shannon.Flower.Wide
