module

public import Shannon.TagBound

@[expose] public section

/-!
# Sharing a block between two competing tests

Write two copies of the alphabet, one for each side of the split.
If a weak triple meets the common block `u`, the other two letters must
come from the same side. This lets us recover the side of a letter in
`u` without paying for its tag. All other letters pay a factor of 1/2
at each split. The sets on the two sides may overlap.
-/

noncomputable section
namespace Shannon.Layer.Tags
open Tensor Target Flags
open scoped Classical

variable {ι : Type} {T : Graph} {G : Model ι} {u a b s : Finset ι} {w : ι → ℝ}

private def join (G : Model ι) (s b : Finset ι) : Model (↥s ⊕ ↥b) where
  H i j k := match i, j, k with
    | .inl x, .inl y, .inl z => G.H x y z
    | .inr x, .inr y, .inr z => G.H x y z
    | _, _, _ => False
  diag i := by cases i <;> exact G.diag _

private lemma add (V : Global T) (g : Symm G) {v : ↥s ⊕ ↥b → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (block G s).price V (v ∘ Sum.inl) + (block G b).price V (v ∘ Sum.inr) ≤
      (join G s b).price V v := by
  let l : Finset (↥s ⊕ ↥b) := Finset.univ.image Sum.inl
  let r : Finset (↥s ⊕ ↥b) := Finset.univ.image Sum.inr
  have left : (block G s).price V (v ∘ Sum.inl) ≤ cost V (join G s b) v l :=
    map_price V (fun _ => hv _) (fun i =>
      ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      (fun _ => le_rfl) (fun _ _ _ _ _ _ e => e)
  have right : (block G b).price V (v ∘ Sum.inr) ≤ cost V (join G s b) v r :=
    map_price V (fun _ => hv _) (fun i =>
      ⟨Sum.inr i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      (fun _ => le_rfl) (fun _ _ _ _ _ _ e => e)
  have sym : Symm (join G s b) := by
    constructor <;> intro i j k h <;> cases i <;> cases j <;> cases k <;>
      simp only [join] at * <;> first | exact h.elim | exact g.rot h | exact g.swap h
  rw [← cost_univ V (join G s b)]
  refine (add_le_add left right).trans (sum_cost V hv (Finset.subset_univ _) (Finset.subset_univ _)
    sym ?_ ?_)
  all_goals
    intro i j k hi hj hk e
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hk
    exact e

/-- Halve all weights outside the common block. -/
def half (u : Finset ι) (w : ι → ℝ) (i : ι) :=
  (if i ∈ u then 1 else 1 / 2 : ℝ) * w i

lemma half_pos (u : Finset ι) (hw : ∀ i, 0 ≤ w i) (i) : 0 ≤ half u w i :=
  mul_nonneg (by split <;> norm_num) (hw _)

/-- Split off `b` at half weight. On the remaining side `a`, keep the
full weight of each letter in `u`. -/
theorem split (V : Global T) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (h : Apart G u a b) :
    cost V G (half u w) a + (1 / 2) * cost V G w b ≤ cost V G w (a ∪ b) := by
  let I := ↥a ⊕ ↥b
  let f : I → ↥(a ∪ b) := Sum.elim
    (fun i => ⟨i, Finset.mem_union_left _ i.property⟩)
    (fun i => ⟨i, Finset.mem_union_right _ i.property⟩)
  let c : Code (block G (a ∪ b)) (join G a b) := {
    letter := f
    tag := Sum.elim (fun _ => 0) (fun _ => 1)
    read := Sum.elim (fun i => i.val ∈ u) (fun _ => False)
    pair := by
      intro i j k e p
      cases i with
      | inr i => exact False.elim p
      | inl i =>
        cases j <;> cases k
        · rfl
        · exact (h p (Subtype.property _) (Subtype.property _) e).elim
        · exact (h p (Subtype.property _) (Subtype.property _) (g.swap (g.rot (g.rot e)))).elim
        · rfl
    proj := by
      intro i j k e p q
      cases i <;> cases j <;> cases k <;> simp at p q <;> exact e }
  let v : ↥(a ∪ b) → ℝ := fun i => w i
  have hv (i) : 0 ≤ v i := hw _
  have hl (i : I) : 0 ≤ c.lifted v i := mul_nonneg (by split <;> norm_num) (hv _)
  have sym : Symm (block G (a ∪ b)) := ⟨fun h => g.rot h, fun h => g.swap h⟩
  have h := (add V g hl).trans (c.bound v V hv sym)
  unfold cost
  rw [← (block G b).scale V _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simpa [Function.comp_def, c, Code.lifted, f, v, half] using h

private lemma keep_cost (V : Global T) :
    cost V G (half u w) u = cost V G w u := by
  unfold cost
  congr 1
  funext i
  simp [half, i.property]

private lemma half_cost (V : Global T) (h : Disjoint u a) :
    cost V G (half u w) a = 1 / 2 * cost V G w a := by
  have he : (fun i : a => half u w i.val) = fun i : a => 1 / 2 * w i.val := by
    ext i
    simp [half, Finset.disjoint_right.mp h i.property]
  unfold cost
  rw [he, (block G a).scale V _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Split off `a`, then `b`, then separate `u` and `c` for free.
The first split halves `a`. Both splits halve `b` and `c`.
The common block `u` retains its full weight throughout. -/
theorem nested (V : Global T) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    {c : Finset ι} (db : Disjoint u b) (dc : Disjoint u c)
    (left : Apart G u (u ∪ c ∪ b) a) (right : Apart G u (u ∪ c) b)
    (free : Apart G u (u ∪ c) c)
    (le : u ∪ c ∪ b ∪ a ⊆ s) :
    cost V G w u + (1 / 2 * cost V G w a + 1 / 4 * cost V G w b +
      1 / 4 * cost V G w c) ≤ cost V G w s := by
  have first := split V g hw left
  have second := split V g (half_pos u hw) right
  have last := sum_cost (G := G) V (half_pos u (half_pos u hw))
    (Finset.subset_union_left (s₁ := u) (s₂ := c)) Finset.subset_union_right g
    (fun _ _ _ hi hj hk => free hi (Finset.mem_union_left _ hj) hk)
    (fun _ _ _ hi hj hk e => free hk (Finset.mem_union_right _ hi) hj (g.rot (g.rot e)))
  rw [keep_cost, keep_cost, half_cost V dc, half_cost V dc] at last
  rw [half_cost V db] at second
  exact le_trans (by linarith only [first, second, last]) (cost_mono V G w le)

/-- Suppose every crossing through `u` has two letters in `a` outside `b`.
Keep all of `u` and average the prices with and without those letters. -/
theorem half_sum (V : Global T) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (hu : u ⊆ s) (ha : a ⊆ s) (hb : b ⊆ a)
    (left : Apart G u u a) (right : Apart G u a b) :
    cost V G w u + 1 / 2 * cost V G w a + 1 / 2 * cost V G w b ≤ cost V G w s := by
  have db := Finset.disjoint_left.mpr (fun i hi hj => left hi hi (hb hj) (G.diag i))
  have cross : Apart G u (u ∪ b) a := by
    intro i j k hi hj hk e
    exact (Finset.mem_union.mp hj).elim (fun h => left hi h hk e)
      (fun h => right hi hk h (g.swap (g.rot (g.rot e))))
  have no : Apart G u (u ∪ b) b := fun _ _ _ hi hj hk => cross hi hj (hb hk)
  have sub := Finset.union_subset hu (hb.trans ha)
  have h := nested V g hw db db (a := a)
    (by rw [Finset.union_assoc, Finset.union_idempotent]; exact cross) no no
    (Finset.union_subset (Finset.union_subset sub (hb.trans ha)) ha)
  linarith only [h]

end Shannon.Layer.Tags
