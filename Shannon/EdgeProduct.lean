module

public import Shannon.EdgeHost

@[expose] public section

/-!
# Cost of an adaptive host

Reading the mask at each position defines a quotient of the physical
product. Every contact has price one, so the price of the product is
exactly the price of the signed factor.
-/

noncomputable section
namespace Shannon.Edge

open Tensor Target Region
open scoped NNReal

variable {V : Global cap} {g : Grid} (d : Contacts V g) (ids : ℕ → ℕ) (a : ℝ)

private def product : List ℕ → Graph
  | [] => signed.graph ![a,1,1] ⟨1,zero_lt_one⟩
  | i::xs => Signed.product (d.graph (ids i)) (product xs)

private def read : (xs : List ℕ) → Cell → (product d ids a xs).val.Letter
  | [], x => x.2
  | i::xs, x => (bit x.1 i,read xs x)

private lemma product_value (xs : List ℕ) :
    V.val (product d ids a xs) = A V a 1 1 := by
  induction xs with
  | nil => exact (signed.eq V (w := ![a,1,1]) ⟨1,zero_lt_one⟩).symm
  | cons i xs ih =>
    rw [product,V.multiply _ _ _ rfl,Contacts.graph_price,ih,one_mul]

private lemma relation (xs : List ℕ) (x y z : Cell)
    (hr : (product d ids a xs).val.H (read d ids a xs x) (read d ids a xs y)
       (read d ids a xs z)) :
    Ak 2 x.2 y.2 z.2 ∧ ∀ i ∈ xs,S2 (bit x.1 i) (bit y.1 i) (bit z.1 i) := by
  induction xs with
  | nil => exact ⟨hr,by simp⟩
  | cons i xs ih =>
    obtain ⟨ha,hb⟩ := ih hr.2
    refine ⟨ha,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|hm
    · exact hr.1
    · exact hb _ hm

private lemma reading_weight (ha : 0 ≤ a) (xs : List ℕ) (hn : xs.Nodup) (x : Cell) :
    ((product d ids a xs).val.mass (read d ids a xs x) : ℝ) = mass d ids a xs.toFinset x := by
  induction xs with
  | nil =>
    change ((![a,(1:ℝ),1] x.2).toNNReal : ℝ) = _
    rcases x with ⟨m,k⟩
    fin_cases k <;> simp [mass,Real.coe_toNNReal _ ha]
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hn
    change (((![d.X (ids i),d.Y (ids i)] (bit x.1 i)).toNNReal *
      (product d ids a xs).val.mass (read d ids a xs x) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul,ih hx]
    have h : i ∉ xs.toFinset := by simpa
    simp only [mass,List.toFinset_cons,Finset.prod_insert h,mul_assoc]
    by_cases he : i ∈ x.1 <;>
      simp [bit,scalar,he,Real.coe_toNNReal _ (d.xp _).le,Real.coe_toNNReal _ (d.yp _).le]

variable {d ids a} {P : Mask} {s : Bool} {C : Centers} {c : ℝ}

theorem Earn.price (h : Earn d ids a P s C c) (ha : 0 ≤ a) :
    1+a*c ≤ A V a 1 1 := by
  rw [← product_value d ids a P.toList]
  refine Has.bound h _ (read d ids a P.toList) ?_ ?_
  · intro x y z hx hy hz hr
    obtain ⟨he,hb⟩ := relation d ids a P.toList x y z hr
    refine ⟨he,fun i => ?_⟩
    by_cases hm : i ∈ P
    · exact hb _ (by simpa)
    · simp [bit,show i ∉ x.1 from fun t => hm (hx.1 t),
        show i ∉ y.1 from fun t => hm (hy.1 t),show i ∉ z.1 from fun t => hm (hz.1 t),S2]
  · intro x _
    simpa only [Finset.toList_toFinset,host] using
      reading_weight d ids a ha P.toList P.nodup_toList x

end Shannon.Edge
end
