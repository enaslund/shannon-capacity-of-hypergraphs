module

public import Shannon.TagProduct

public import Shannon.Layer

@[expose] public section

/-!
# A ternary charge on the four letters at rank zero
-/

noncomputable section
namespace Shannon.Layer.Active.Return.Leaf
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

open scoped Fin.CommRing

variable {V : Global cap} {η a b z t : ℝ} {n : ℕ}


/-- The single return is letter 3. Letter 2 is the ordinary type Z.
The proper triples are 013 and 233, in any order. -/
def pattern (a b c : Fin 4) :=
  let l := [a,b,c]
  (a == b && b == c) || (3 ∈ l && ((0 ∈ l && 1 ∈ l) || (2 ∈ l && l.count 3 == 2)))

def alphabet : Model (Fin 4) := ⟨fun i j k => pattern i j k,by decide⟩

abbrev Seq (n : ℕ) := Fin n → Fin 4

def one (x : Seq n) := ∃ j, ∀ i, x i = 3 ↔ i = j
def α : Fin 4 → Fin 3 := ![0,1,1,2]
def β : Fin 4 → Fin 3 := ![0,0,1,0]

def encode (x : Seq n) : Word (Fin n ⊕ Fin n) := Sum.elim (α ∘ x) (β ∘ x)
def charge (x : Seq n) := res (encode x)
def digit (i : Fin 4) := α i + β i

variable {x y z : Seq n}

lemma injective : Function.Injective (encode (n := n)) := by
  intro x y e
  funext i
  exact (show ∀ a b, α a = α b → β a = β b → a = b by decide) _ _
    (congrFun e (Sum.inl i)) (congrFun e (Sum.inr i))

lemma single_of (h : one x) : single (encode x) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨Sum.inl i,?_⟩
  rintro (j|j)
  · exact (show ∀ a, α a = 2 ↔ a=3 by decide) _ |>.trans
      ((hi j).trans (by simp))
  · simp only [encode,Sum.elim_inr,Function.comp_apply,reduceCtorEq]
    exact iff_false_intro ((show ∀ a, β a ≠ 2 by decide) _)

lemma charge_eq (x : Seq n) : charge x = res (digit ∘ x) := by
  simp [charge,res,encode,Fintype.sum_sum_type,digit,Finset.sum_add_distrib]

lemma line (h : (Tags.words alphabet n).H x y z) :
    C3 (charge x) (charge y) (charge z) := by
  rw [charge_eq,charge_eq,charge_eq]
  apply residue_line
  exact fun i => (show ∀ a b c, pattern a b c → C3 (digit a) (digit b) (digit c) by
    unfold C3; decide) _ _ _ (h i)

lemma together (hx : one x) (hy : one y) (hz : one z)
    (h : (Tags.words alphabet n).H x y z) (e : charge x = charge y)
    (i : Fin n) (px : x i = 3) (py : y i = 3) : z i = 3 := by
  obtain ⟨ix,ex⟩ := hx
  obtain ⟨iy,ey⟩ := hy
  obtain ⟨j,ez⟩ := hz
  obtain rfl := (ex i).mp px
  obtain rfl := (ey i).mp py
  by_contra f
  have ne : i ≠ j := (ez i).not.mp f
  have v (k : Fin n) (nk : k ≠ j) : digit (x k) = digit (y k) := by
    by_cases ek : k=i
    · rw [ek,px,py]
    exact (show ∀ a b c, pattern a b c → a ≠ 3 → b ≠ 3 → c ≠ 3 → digit a = digit b by
      decide) _ _ _ (h k) ((ex k).not.mpr ek) ((ey k).not.mpr ek) ((ez k).not.mpr nk)
  have dj : digit (x j) ≠ digit (y j) :=
    (show ∀ a b c, pattern a b c → a ≠ 3 → b ≠ 3 → c=3 → digit a ≠ digit b by
      decide) _ _ _ (h j) ((ex j).not.mpr ne.symm) ((ey j).not.mpr ne.symm) ((ez j).mpr rfl)
  rw [charge_eq,charge_eq,res,res,← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (digit ∘ y) (Finset.mem_univ j)] at e
  have z : ∑ k ∈ Finset.univ.erase j, (digit ∘ x) k = ∑ k ∈ Finset.univ.erase j, (digit ∘ y) k :=
    Finset.sum_congr rfl fun k hk => v k (Finset.mem_erase.mp hk).1
  rw [z] at e
  exact dj (add_right_cancel e)

lemma aligned (hx : one x) (hy : one y) (hz : one z)
    (h : (Tags.words alphabet n).H x y z) (e : charge x = charge y) (f : charge y = charge z) :
    (words _).H (encode x) (encode y) (encode z) := by
  have rot {x y z : Seq n} (h : (Tags.words alphabet n).H x y z) :
      (Tags.words alphabet n).H y z x :=
    fun i => (show ∀ a b c, pattern a b c → pattern b c a by decide) _ _ _ (h i)
  have aux : ∀ a b c, pattern a b c → (a=3 → b=3 → c=3) → (b=3 → c=3 → a=3) →
      (c=3 → a=3 → b=3) → C3 (α a) (α b) (α c) ∧ C3 (β a) (β b) (β c) := by
    unfold C3; decide
  have v (i) := aux _ _ _ (h i) (together hx hy hz h e i) (together hy hz hx (rot h) f i)
    (together hz hx hy (rot (rot h)) (e.trans f).symm i)
  rintro (i|i)
  · exact (v i).1
  · exact (v i).2

end Shannon.Layer.Active.Return.Leaf
