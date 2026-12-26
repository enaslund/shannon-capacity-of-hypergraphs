module

public import Shannon.Profile
public import Shannon.TensorLaws

@[expose] public section

/-!
# A convex ordered section from the simultaneous valuation

To average two binary inputs, take the disjoint union of their scaled
copies. Its two letters with the same role form an independent pair.
The resulting quotient has the averaged weights. Scaling uses the product
with a singleton of positive mass, so no zero graph enters the argument.
-/

noncomputable section

namespace Shannon.Binary
open Tensor
open scoped NNReal

/-- The second weight one guarantees a nonzero graph, even at the origin. -/
def sun (x : ℝ) : Graph :=
  ⟨Weighted.sun x.toNNReal 1, (1 : Fin 2), by simp [Weighted.sun]⟩

def atom (a : ℝ) (ha : 0 < a) : Graph :=
  ⟨Weighted.atom a.toNNReal, (), Real.toNNReal_pos.mpr ha⟩

def scaled (a : ℝ) (ha : 0 < a) (x : ℝ) : Graph :=
  ⟨(atom a ha).val.prod (sun x).val, ((), (1 : Fin 2)), by
    simp [atom, sun, Weighted.prod, Weighted.atom, Weighted.sun, Real.toNNReal_pos, ha]⟩

def union (g k : Graph) : Graph :=
  ⟨g.val.pair false k.val, by
    obtain ⟨i,hi⟩ := g.property
    exact ⟨Sum.inl i, hi⟩⟩

variable {T : Graph} (V : Global T)

/-- The actual price section, extended to negative arguments by its value at zero. -/
def s (x : ℝ) : ℝ := V.val (sun x)

lemma atom_price (a : ℝ) (ha : 0 < a) : V.val (atom a ha) = a := by
  apply le_antisymm
  · refine (V.bounds _).2.trans ?_
    change (∑ _ : Unit, (a.toNNReal : ℝ)) ≤ a
    simp [Real.coe_toNNReal _ ha.le]
  · simpa [atom,Weighted.atom,Real.coe_toNNReal _ ha.le] using V.singleton (atom a ha) ()

lemma scale_price (a : ℝ) (ha : 0 < a) (x : ℝ) :
    V.val (scaled a ha x) = a * s V x := by
  rw [V.multiply (atom a ha) (sun x) _ rfl, atom_price]
  rfl

lemma union_price (g k : Graph) : V.val (union g k) = V.val g + V.val k :=
  V.additive g k _ rfl

/-- A disjoint union of two singleton graphs, one possibly of zero mass. -/
def two (u v : ℝ≥0) : Weighted :=
  (Weighted.atom u).pair false (Weighted.atom v)

private lemma two_code (u v : ℝ≥0) :
    IsCode (two u v).H (fun (i : Unit ⊕ Unit) (_ : Fin 1) ↦ i) := by
  intro i j k h
  have he := h 0
  cases i <;> cases j <;> cases k <;>
    simp [two,Weighted.atom,Weighted.pair] at he ⊢

lemma two_bound (u v : ℝ≥0) (h : ∃ i, 0 < (two u v).mass i) :
    (u : ℝ) + v ≤ V.val ⟨two u v,h⟩ := by
  have hb := V.code_bound ⟨two u v,h⟩ (by decide : 0 < 1) _ (two_code u v)
  simpa [Fintype.sum_sum_type,two,Weighted.pair,Weighted.atom] using hb

/-- Mass of the i-th letter in the scaled copy. -/
def weight (a x : ℝ) (i : Fin 2) : ℝ≥0 :=
  a.toNNReal * (sun x).val.mass i

private lemma has_mass {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < x ∨ 0 < y) (i : Fin 2) :
    ∃ j, 0 < (two (weight a x i) (weight b y i)).mass j := by
  rcases h with hx | hy
  · refine ⟨Sum.inl (), mul_pos (Real.toNNReal_pos.mpr ha) ?_⟩
    by_cases hi : i = 0 <;> simp [sun,Weighted.sun,hi,Real.toNNReal_pos,hx]
  · refine ⟨Sum.inr (), mul_pos (Real.toNNReal_pos.mpr hb) ?_⟩
    by_cases hi : i = 0 <;> simp [sun,Weighted.sun,hi,Real.toNNReal_pos,hy]

private def blocks {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < x ∨ 0 < y) (i : Fin 2) : Graph :=
  ⟨two (weight a x i) (weight b y i), has_mass ha hb h i⟩

/-- A triple cannot change copies at a disjoint union. In a single copy
the three roles must form a weak binary triple. -/
private def projection {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < x ∨ 0 < y) :
    Projection (union (scaled a ha x) (scaled b hb y)).val (sun (a*x+b*y)).val
      (fun i ↦ (blocks ha hb h i).val) where
  map i := fun
    | .inl _ => .inl ((),i)
    | .inr _ => .inr ((),i)
  projects := by
    intro i j k r s t he
    cases r <;> cases s <;> cases t <;>
      simp [union,scaled,atom,sun,Weighted.pair,Weighted.prod,Weighted.atom,
        Weighted.sun] at he ⊢ <;> assumption
  within := by
    intro i r s t he
    cases r <;> cases s <;> cases t <;>
      simp [blocks,two,union,scaled,atom,Weighted.pair,Weighted.prod,Weighted.atom] at he ⊢
  weights := by
    intro i r
    cases r <;> rfl

lemma convex : ConvexOn ℝ (Set.Ici 0) (s V) := by
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  by_cases h : 0 < x ∨ 0 < y
  · have hsum : 0 ≤ a*x + b*y := by positivity
    have hq := V.quotient (union (scaled a ha x) (scaled b hb y)) (sun (a*x+b*y))
      (blocks ha hb h) (projection ha hb h)
    rw [union_price, scale_price, scale_price] at hq
    apply hq
    intro i
    refine le_trans ?_ (two_bound V (weight a x i) (weight b y i) (has_mass ha hb h i))
    change Fin 2 at i
    by_cases hi : i = 0
    · simp [sun,Weighted.sun,weight,hi,Real.coe_toNNReal _ hsum,Real.coe_toNNReal _ ha.le,
        Real.coe_toNNReal _ hb.le,Real.coe_toNNReal _ hx,Real.coe_toNNReal _ hy]
    · simp [sun,Weighted.sun,weight,hi,Real.coe_toNNReal _ ha.le,Real.coe_toNNReal _ hb.le,hab]
  · push Not at h
    rw [le_antisymm h.1 hx, le_antisymm h.2 hy, ← add_mul, hab]
    simp [← add_mul, hab]

theorem bounds : SunBounds (s V) where
  convex := convex V
  lower x hx := by
    apply max_le
    · simpa [sun,Weighted.sun,Real.coe_toNNReal _ hx,s] using V.singleton (sun x) (0 : Fin 2)
    · simpa [sun,Weighted.sun,s] using V.singleton (sun x) (1 : Fin 2)
  upper x hx := by
    refine (V.bounds (sun x)).2.trans ?_
    change (∑ i : Fin 2, ((sun x).val.mass i : ℝ)) ≤ 1+x
    rw [Fin.sum_univ_two]
    simp [sun,Weighted.sun,Real.coe_toNNReal _ hx,add_comm]

private lemma unit_masses : ∀ i, (sun 1).val.mass i = 1 := by
  intro i
  simp [sun,Weighted.sun]

/-- For a target other than S₂ this is in general only a lower bound. -/
theorem dominate : capacity S2 ≤ s V 1 := V.dominate (sun 1) unit_masses

theorem exact_sunflower (W : Global (sun 1)) : s W 1 = capacity S2 :=
  W.exact_unweighted unit_masses

/-- There is a binary price profile attaining the sunflower capacity.
It comes from a single simultaneous valuation on all nonzero graphs. -/
theorem exists_sunflower :
    ∃ (W : Global (sun 1)) (h x : ℝ → ℝ), SunBounds (s W) ∧ s W 1 = capacity S2 ∧
      MinProfile (s W) h x ∧ ProfileInequalities h x := by
  obtain ⟨W⟩ := global_exists (sun 1)
  obtain ⟨h,x,M⟩ := (bounds W).exists_minProfile
  exact ⟨W,h,x,bounds W,exact_sunflower W,M,M.inequalities (bounds W)⟩


/-- A binary alphabet with arbitrary nonnegative first weight and
strictly positive second weight. -/
def weighted (a b : ℝ) (hb : 0 < b) : Graph :=
  ⟨Weighted.sun a.toNNReal b.toNNReal, (1 : Fin 2), Real.toNNReal_pos.mpr hb⟩

/-- The second weight zero is interpreted by deletion of that letter. -/
def S (a b : ℝ) : ℝ :=
  if hb : 0 < b then V.val (weighted a b hb) else a

@[simp] theorem section_one (a : ℝ) : S V a 1 = s V a := by
  rw [S, dite_eq_left zero_lt_one, s]
  congr 1
  exact Subtype.ext (by simp [weighted,sun])

/-- This relates the two-variable price to any copy of the same graph,
independently of the choice of a positive vertex in its definition. -/
theorem value {g : Graph} {a b : ℝ} (hb : 0 < b)
    (hg : g.val = Weighted.sun a.toNNReal b.toNNReal) : V.val g = S V a b := by
  rw [S, dite_eq_left hb]
  exact congrArg V.val (Subtype.ext hg)

private lemma scale_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (i : Fin 2) :
    (scaled b hb (a/b)).val.mass ((),i) = (weighted a b hb).val.mass i := by
  by_cases hi : i = 0
  · apply NNReal.eq
    simp [hi, scaled, atom, sun, weighted, Weighted.prod, Weighted.atom, Weighted.sun,
      Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb.le,
      Real.coe_toNNReal _ (div_nonneg ha hb.le), mul_div_cancel₀ _ hb.ne']
  · simp [hi,scaled,atom,sun,weighted,Weighted.prod,Weighted.atom,Weighted.sun]

theorem homogeneity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    S V a b = b * S V (a/b) 1 := by
  rw [section_one, ← scale_price V b hb, S, dite_eq_left hb]
  apply le_antisymm
  · exact V.transport _ _
      ⟨fun i ↦ ((),i), fun _ _ _ h ↦ h.2, scale_mass ha hb⟩
  · exact V.transport _ _
      ⟨fun i ↦ i.2, fun _ _ _ h ↦ ⟨trivial,h⟩, fun i ↦ (scale_mass ha hb i.2).symm⟩

/-- Lower estimate in bits for an arbitrary ordered binary gate.
Together with the exact input price in MinProfile this is the rule
used at every logarithmic step in a product. -/
theorem profile_lower {h x : ℝ → ℝ} (M : MinProfile (s V) h x)
    {p a b : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    h p + p * rightBound a + (1-p) * rightBound b ≤ rightBound (S V a b) := by
  have hm := M.minimum p hp (a/b) (div_pos ha hb)
  have hs := (bounds V).pos (div_pos ha hb).le
  rw [homogeneity V ha.le hb, section_one]
  unfold rightBound at hm ⊢
  rw [Real.log_mul hb.ne' hs.ne', add_div]
  rw [Real.log_div ha.ne' hb.ne', sub_div] at hm
  linarith

end Shannon.Binary
