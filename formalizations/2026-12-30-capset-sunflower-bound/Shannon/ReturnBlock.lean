module

public import Shannon.ReturnWord

@[expose] public section

/-!
# Cost of the words with a single return
-/

noncomputable section
namespace Shannon.Layer.Active.Return.Leaf
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

open scoped Fin.CommRing

variable {V : Global cap} {η a b z t : ℝ} {n : ℕ}


private lemma same_charge (hη : 0 ≤ η) (R : RankBound V η)
    (w : Seq n → ℝ) (hw : ∀ x, 0 ≤ w x) (a : Fin 3) :
    let s := (Finset.univ.filter one).filter (fun x : Seq n => charge x = a)
    η * ∑ x ∈ s, w x ≤ cost V (Tags.words alphabet n) w s := by
  intro s
  let ι := Fin n ⊕ Fin n
  let r (x : Seq n) : Fin (Fintype.card ι + 1) :=
    ⟨(ones (encode x)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  let t j := s.filter (fun x => r x = j)
  let v j := (η) * ∑ x ∈ t j, w x
  have elem {i x} (h : x ∈ t i) : one x ∧ charge x = a ∧ r x = i := by
    simp only [t,s,Finset.mem_filter,Finset.mem_univ,true_and] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  have e : ∑ j, v j = (η) * ∑ x ∈ s, w x := by
    unfold v t
    rw [← Finset.mul_sum,Finset.sum_fiberwise]
  rw [← e,← independent_price V v (fun j => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => hw _))]
  apply quotient V _ _ _ s t _ hw (fun _ => Finset.filter_subset _ _)
  · intro i j k x y z hx hy hz h
    obtain ⟨px,ex,rfl⟩ := elem hx
    obtain ⟨py,ey,rfl⟩ := elem hy
    obtain ⟨pz,ez,rfl⟩ := elem hz
    exact ⟨Fin.ext (ranks_equal (single_of px) (single_of py) (single_of pz)
        (aligned px py pz h (ex.trans ey.symm) (ey.trans ez.symm)) (ex.trans ey.symm)),
      Fin.ext (ranks_equal (single_of py) (single_of pz) (single_of px)
        (rot (aligned px py pz h (ex.trans ey.symm) (ey.trans ez.symm))) (ey.trans ez.symm))⟩
  · intro i
    have one (x : t i) := single_of (elem x.property).1
    choose p hp using one
    unfold v
    rw [← Finset.sum_coe_sort]
    refine R (block (Tags.words alphabet n) (t i)) _ (fun x => hw x.val)
      (fun x => encode x.val) p i.val (injective.comp Subtype.val_injective) hp
      (fun x => congrArg Fin.val (elem x.property).2.2) ?_
    intro x y z h
    obtain ⟨px,ex,_⟩ := elem x.property
    obtain ⟨py,ey,_⟩ := elem y.property
    obtain ⟨pz,ez,_⟩ := elem z.property
    exact aligned px py pz h (ex.trans ey.symm) (ey.trans ez.symm)

lemma single_price (hη : 0 ≤ η) (R : RankBound V η)
    (w : Seq n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    capacity C3/3 * (η * ∑ x ∈ Finset.univ.filter one, w x) ≤ (Tags.words alphabet n).price V w := by
  let s := Finset.univ.filter (one (n := n))
  let u a := s.filter fun x => charge x = a
  let v a := η * ∑ x ∈ u a, w x
  have e : ∑ a, v a = η * ∑ x ∈ s, w x := by
    unfold v u
    rw [← Finset.mul_sum,Finset.sum_fiberwise]
  rw [← e,← cost_univ]
  refine (average V v (fun i => mul_nonneg hη (Finset.sum_nonneg fun x _ => hw x))).trans
    (quotient V _ _ ternary _ u v hw (fun _ => Finset.subset_univ _) ?_ (same_charge hη R w hw))
  intro i j k x y z hx hy hz h
  rw [← (Finset.mem_filter.mp hx).2,← (Finset.mem_filter.mp hy).2,← (Finset.mem_filter.mp hz).2]
  exact line h

private lemma restricted (w : Fin 4 → ℝ) (p : Fin n → Fin 4 → Prop) :
    ∑ x ∈ Finset.univ.filter (fun x => ∀ i, p i (x i)), Tags.weight w x =
      ∏ i, ∑ j : Fin 4, if p i j then w j else 0 := by
  rw [Finset.sum_filter,Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rename_i h
    exact (Finset.prod_ite_of_true (fun i _ => h i) _ _).symm
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

lemma single_sum (n : ℕ) (a b z t : ℝ) :
    ∑ x ∈ Finset.univ.filter (one (n := n+1)), Tags.weight ![a,b,z,t] x =
      (n+1:ℕ) * (t * (a+b+z)^n) := by
  let D (j : Fin (n+1)) := Finset.univ.filter (fun x : Seq (n+1) => ∀ i, x i = 3 ↔ i = j)
  have e : Finset.univ.filter one = Finset.univ.biUnion D := by ext x; simp [one,D]
  have disj : (↑(Finset.univ : Finset (Fin (n+1))) : Set _).PairwiseDisjoint D := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro x hi hj
    exact hij (((Finset.mem_filter.mp hj).2 i).mp (((Finset.mem_filter.mp hi).2 i).mpr rfl))
  rw [e,Finset.sum_biUnion disj]
  have aux (j : Fin (n+1)) :
      ∑ x ∈ D j, Tags.weight ![a,b,z,t] x = t * (a+b+z)^n := by
    unfold D
    refine Eq.trans ?_ ((restricted ![a,b,z,t] (fun i l => l=3 ↔ i=j)).trans ?_)
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · norm_num [Fin.sum_univ_succ]
    · rw [Finset.prod_congr rfl (g := fun _ => a+b+z) ?_]
      · simp
      intro i hi
      norm_num [Fin.sum_univ_succ,(Finset.mem_erase.mp hi).1]
      ring
  simp [aux]

theorem power (hη : 0 ≤ η) (R : RankBound V η) (n : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    capacity C3/3 * (η * ((n+1:ℕ) * (t * (a+b+z)^n))) ≤
      (alphabet.price V ![a,b,z,t])^(n+1) := by
  have hw (i) : 0 ≤ ![a,b,z,t] i := by fin_cases i <;> assumption
  rw [← Tags.price_words V alphabet hw,← single_sum]
  exact single_price hη R _ (Tags.pos hw)

end Shannon.Layer.Active.Return.Leaf
