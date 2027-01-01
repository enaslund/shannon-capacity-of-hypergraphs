module

public import Shannon.Global
public import Mathlib.Data.Set.Card

/-!
# Ordered addition of subsets

Use a common multiplicative valuation, chosen to equal capacity on our target.
The distinguished role (usually the midpoint) in the first part forces
both other roles there.
In a power of this binary quotient, the words of any one Hamming weight form
a code. The loss of a factor n + 1 disappears under n-th roots.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor Filter
open scoped Classical Topology

variable {T : Graph} (V : Global T)

/-- The earlier of two parts is labelled true. -/
private def binary (e : Bool) (w : Bool → ℝ) (hw : ∀ i, 0 < w i) : Graph :=
  ⟨⟨Bool, fun x y z => (if e then x else y) = true →
    (if e then y else x) = true ∧ z = true,
    fun _ h => by simpa using h, fun i => (w i).toNNReal⟩, true, Real.toNNReal_pos.mpr (hw _)⟩

private lemma binary_le (e : Bool) (w : Bool → ℝ) (hw : ∀ i, 0 < w i) :
    w true + w false ≤ V.val (binary e w hw) := by
  let Q := binary e w hw
  have step (n : ℕ) (hn : 0 < n) :
      (w true + w false) ^ n ≤ (n + 1 : ℝ) * V.val Q ^ n := by
    let supp (x : Fin n → Bool) : Set (Fin n) := {i | x i = true}
    let rank (x : Fin n → Bool) : Fin (n + 1) :=
      ⟨(supp x).ncard, Nat.lt_succ_of_le (by simpa using (supp x).ncard_le_card)⟩
    have layer (d : Fin (n+1)) :
        (∑ x : {x // rank x = d}, ∏ i, w (x.val i)) ≤ V.val Q ^ n := by
      have eq (x y : {x // rank x = d}) (h : supp x ≤ supp y) : x = y := by
        have hs := Set.eq_of_subset_of_ncard_le h
          (congrArg Fin.val (y.property.trans x.property.symm)).le
        apply Subtype.ext
        funext i
        have he : x.val i = true ↔ y.val i = true := Set.ext_iff.mp hs i
        exact Bool.eq_iff_iff.mpr he
      have hc : IsCode Q.val.H (fun (x : {x // rank x = d}) => x.val) := by
        intro x y z h
        cases e
        · exact ⟨(eq y x fun i hi => (h i hi).1).symm, eq y z fun i hi => (h i hi).2⟩
        · have h₁ := eq x y fun i hi => (h i hi).1
          exact ⟨h₁, h₁.symm.trans (eq x z fun i hi => (h i hi).2)⟩
      simpa only [Q, binary, Real.coe_toNNReal _ (hw _).le] using V.code_bound Q hn _ hc
    have h := Finset.sum_le_sum (s := Finset.univ) (fun d _ => layer d)
    rw [Fintype.sum_fiberwise rank (fun x => ∏ i, w (x i)),
      ← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ => w)] at h
    simpa [Fintype.sum_bool] using h
  by_contra! h
  have hq := V.pos Q
  have hr := (one_lt_div hq).mpr h
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 hr)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1)))).exists
  simp only [pow_one, pow_zero, ← add_div] at he
  rw [div_lt_one (by positivity), div_pow, lt_div_iff₀ (by positivity)] at he
  exact he.not_ge (step n hn)

variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β]

/-- No midpoint in A with endpoints in B and C. This includes diagonal triples. -/
def Apart (A B C : Set α) : Prop :=
  ∀ ⦃y x z⦄, y ∈ A → x ∈ B → z ∈ C → x + z = y + y → False

lemma Apart.flip {A B C : Set α} (h : Apart A B C) : Apart A C B :=
  fun _ _ _ hy hx hz he => h hy hz hx ((add_comm _ _).trans he)

variable [Fintype α] [Fintype β]

/-- The midpoint relation restricted to an alphabet. -/
def graph (A : Set α) (h : A.Nonempty) : Graph :=
  ⟨⟨A, fun x y z => x.val + z.val = y.val + y.val, fun _ => rfl, fun _ => 1⟩,
    ⟨h.choose, h.choose_spec⟩, zero_lt_one⟩

/-- Extend the valuation by zero to the empty set. -/
def val (A : Set α) : ℝ := if h : A.Nonempty then V.val (graph A h) else 0

variable {A B C : Set α} {D : Set β}

lemma val_pos (h : A.Nonempty) : 0 < val V A := by
  rw [val, dite_eq_left h]
  exact V.pos _

lemma val_nonneg (A : Set α) : 0 ≤ val V A := by
  unfold val
  split
  · exact (V.pos _).le
  · exact le_rfl

@[simp] lemma val_empty : val V (∅ : Set α) = 0 := by simp [val]

lemma val_map (f : α → β) (mf : ∀ x ∈ A, f x ∈ D)
    (hf : ∀ x y z, f x + f z = f y + f y → x + z = y + y) : val V A ≤ val V D := by
  by_cases ha : A.Nonempty
  · have hd := (ha.image f).mono (Set.image_subset_iff.mpr mf)
    rw [val, dite_eq_left ha, val, dite_eq_left hd]
    exact V.transport _ _ ⟨fun x => ⟨f x.val, mf _ x.property⟩,
      fun _ _ _ => hf _ _ _, fun _ => rfl⟩
  rw [val, dite_eq_right ha]
  exact val_nonneg _ _

lemma val_mono (h : A ⊆ B) : val V A ≤ val V B :=
  val_map V id (fun _ hx => h hx) (fun _ _ _ he => he)

lemma one_le_val {x : α} (h : x ∈ A) : 1 ≤ val V A := by
  have ha : A.Nonempty := ⟨_, h⟩
  rw [val, dite_eq_left ha]
  simpa [graph] using V.singleton (graph A ha) ⟨x,h⟩

lemma val_prod (A : Set α) (D : Set β) : val V (A ×ˢ D) = val V A * val V D := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp
  rcases D.eq_empty_or_nonempty with rfl|hd
  · simp
  let a := graph A ha
  let b := graph D hd
  let c : Graph := ⟨a.val.prod b.val,
    (⟨ha.choose, ha.choose_spec⟩, ⟨hd.choose, hd.choose_spec⟩), by
      simp [a,b,Weighted.prod,graph]⟩
  rw [val, dite_eq_left (ha.prod hd), val, dite_eq_left ha, val, dite_eq_left hd, ← V.multiply a b c rfl]
  exact le_antisymm
    (V.transport _ _ ⟨fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩),
      fun _ _ _ he => Prod.ext he.1 he.2, fun _ => one_mul _⟩)
    (V.transport _ _ ⟨fun x => ⟨(x.1.val,x.2.val), x.1.property, x.2.property⟩,
      fun _ _ _ he => ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩, fun _ => (one_mul _).symm⟩)

private lemma val_split (e : Bool) (h : Apart A A B)
    (k : if e then Apart B A B ∧ Apart B A A else Apart A B B) :
    val V A + val V B ≤ val V (A ∪ B) := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp
  rcases B.eq_empty_or_nonempty with rfl|hb
  · simp
  let S (i : Bool) := if i then A else B
  have hs (i) : (S i).Nonempty := by cases i <;> assumption
  let w i := V.val (graph (S i) (hs i))
  have hw (i) : 0 < w i := V.pos _
  let G := graph (A ∪ B) (ha.mono Set.subset_union_left)
  let Q := binary e w hw
  have sub (i) : S i ⊆ A ∪ B := by
    cases i
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  let blocks (i : Bool) := graph (S i) (hs i)
  have proj : Projection G.val Q.val (fun i => (blocks i).val) := by
    refine ⟨fun i x => ⟨x.val, sub i x.property⟩, ?_, fun _ _ _ _ he => he, fun _ _ => rfl⟩
    intro i j l x y z he hj
    cases e
    · change j = true at hj
      subst j
      cases i <;> cases l
      · exact (k y.property x.property z.property he).elim
      · exact (h.flip y.property x.property z.property he).elim
      · exact (h y.property x.property z.property he).elim
      · exact ⟨rfl,rfl⟩
    · change i = true at hj
      subst i
      change Apart B A B ∧ Apart B A A at k
      cases j <;> cases l
      · exact (k.1 y.property x.property z.property he).elim
      · exact (k.2 y.property x.property z.property he).elim
      · exact (h y.property x.property z.property he).elim
      · exact ⟨rfl,rfl⟩
  rw [val, dite_eq_left ha, val, dite_eq_left hb, val, dite_eq_left (ha.mono Set.subset_union_left)]
  exact (binary_le V e w hw).trans (V.quotient G Q blocks proj fun i => (Real.coe_toNNReal _ (hw i).le).le)

/-- Add a first block A to the remainder B. -/
lemma val_add (h : Apart A A B) (k : Apart A B B) : val V A + val V B ≤ val V (A ∪ B) :=
  val_split V false h k

/-- A variant using the first endpoint as distinguished role. -/
lemma val_endpoint (h : Apart A A B) (k : Apart B A B) (l : Apart B A A) :
    val V A + val V B ≤ val V (A ∪ B) :=
  val_split V true h ⟨k,l⟩

end Shannon.Five
