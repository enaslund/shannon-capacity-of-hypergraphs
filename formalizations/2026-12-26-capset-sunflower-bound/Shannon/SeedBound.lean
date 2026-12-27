module

public import Shannon.Inputs
public import Shannon.Cube

@[expose] public section

/-!
# Weighted quotient trees on binary words

A row with no further choices contributes the sum of its word weights.
Each inner gate prefixes one choice to every path in its two children.
The outer quotient then uses precisely the ordered-triple checks in
`Shannon.Seeds`.
-/

noncomputable section

namespace Shannon.Schedule

open Tensor (Graph Global Model)
open Seeds (Entry Trail Choice row prepend compatible)

variable {T : Graph} (V : Global T)

def entryHost (w : ℕ → ℝ) : Region.Host Entry := ⟨compatible,fun e => w e.1⟩

def inTree (l : List Entry) (e : Entry) := e ∈ l

def priced (w : ℕ → ℝ) (l : List Entry) (r : ℝ) :=
  Region.Has V (entryHost w) (inTree l) r

def tag (b : Bool) (i : Fin 2) : Choice := if b then .S i else .disjoint i

def merge (b : Bool) (l r : List Entry) :=
  l.map (prepend (tag b 0)) ++ r.map (prepend (tag b 1))

variable {V} {w : ℕ → ℝ} {x y : ℝ} {l r : List Entry}

private lemma labeled (c : Choice) (A : priced V w l x) :
    priced V w (l.map (prepend c)) x := by
  refine Region.Has.embed A (prepend c) ?_ ?_ ?_
  · exact fun e he => List.mem_map_of_mem he
  · exact fun _ _ _ _ _ _ => (Seeds.same _ _ _ _).mp
  · exact fun _ _ => rfl

lemma priced.pair (b : Bool) (A : priced V w l x) (B : priced V w r y) :
    priced V w (merge b l r) (Region.gate V b x y) := by
  let p := inTree (l.map (prepend (tag b 0)))
  let q := inTree (r.map (prepend (tag b 1)))
  refine Region.pair (labeled (tag b 0) A) (labeled (tag b 1) B)
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) ?_
  have lift (i : Fin 2) (e : Entry) (h : ![p,q] i e) : ∃ a, prepend (tag b i) a = e := by
    fin_cases i
    · exact (List.mem_map.mp (show e ∈ l.map (prepend (tag b 0)) from h)).imp fun _ h => h.2
    · exact (List.mem_map.mp (show e ∈ r.map (prepend (tag b 1)) from h)).imp fun _ h => h.2
  intro i j k a c d ha hc hd
  obtain ⟨a,rfl⟩ := lift i _ ha
  obtain ⟨c,rfl⟩ := lift j _ hc
  obtain ⟨d,rfl⟩ := lift k _ hd
  cases b
  · exact Seeds.separate
  · exact Seeds.binary

lemma priced.sun (A : priced V w l x) (B : priced V w r y) :
    priced V w (merge true l r) (Binary.S V x y) := A.pair true B

lemma priced.add (A : priced V w l x) (B : priced V w r y) :
    priced V w (merge false l r) (x+y) := A.pair false B

variable (V)

private lemma bare (l : List ℕ) (e : Entry) :
    inTree (row [] l) e ↔ e.1 ∈ l ∧ e.2 = [] := by
  rcases e with ⟨i,t⟩
  simp [inTree,row,eq_comm]

lemma price_row (l : List ℕ) (hw : ∀ i, 0 < w i) (hn : l ≠ []) (hd : l.Nodup) :
    priced V w (row [] l) (l.map w).sum := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    have one : priced V w (row [] [i]) (w i) :=
      Region.point ((bare _ (i,[])).mpr ⟨by simp,rfl⟩) (hw i) rfl
    by_cases h : l = []
    · subst l
      simpa using one
    let p := inTree (row [] [i])
    let q := inTree (row [] l)
    refine Region.pair (s := false) one (ih h hl) ?_ ?_ ?_
    · intro e he
      exact (bare _ _).mpr ⟨List.mem_cons.mpr (Or.inl (List.mem_singleton.mp
        ((bare _ _).mp he).1)),((bare _ _).mp he).2⟩
    · intro e he
      exact (bare _ _).mpr ⟨List.mem_cons_of_mem _ ((bare _ _).mp he).1,((bare _ _).mp he).2⟩
    · have label (b : Fin 2) (x : Entry) (hx : ![p,q] b x) :
          x.2 = [] ∧ b = if x.1 = i then 0 else 1 := by
        fin_cases b
        · obtain ⟨he,ht⟩ := (bare [i] x).mp hx
          exact ⟨ht,by simp [List.mem_singleton.mp he]⟩
        · obtain ⟨he,ht⟩ := (bare l x).mp hx
          have h' : x.1 ≠ i := by rintro e; exact hi (e ▸ he)
          exact ⟨ht,by simp [h']⟩
      intro a b c x y z hx hy hz hxyz
      obtain ⟨tx,ex⟩ := label a x hx
      obtain ⟨ty,ey⟩ := label b y hy
      obtain ⟨tz,ez⟩ := label c z hz
      have h' : x.1 = y.1 ∧ y.1 = z.1 := by
        simpa [entryHost,compatible,tx,ty,tz,Seeds.descend] using hxyz
      simp [Region.split,ex,ey,ez,h'.1,h'.2]

variable {V}

/-- Prefix the paths by the children of a quotient. The tagged union
of their realizing graphs is a new witness on the combined list. -/
lemma priced.node {ι : Type} [Fintype ι] [Nonempty ι]
    (M : Model ι) (root : ι → Choice)
    (project : ∀ {i j k : ι} {x y z : Entry},
      compatible (prepend (root i) x) (prepend (root j) y) (prepend (root k) z) → M.H i j k)
    (paths : ι → List Entry) (entries : List Entry) (p : ι → ℝ)
    (fetch : ∀ i, ∀ e ∈ paths i, prepend (root i) e ∈ entries)
    (A : ∀ i, priced V w (paths i) (p i)) :
    priced V w entries (M.price V p) := by
  choose B hB using fun i => (A i).2
  let F (i : ι) := (hB i).2.some
  let letter (x : Σ i, (B i).val.Letter) := prepend (root x.1) ((F x.1).f x.2)
  let i := Classical.arbitrary ι
  have diag (x : Entry) : compatible x x x := by
    obtain ⟨a,l⟩ := x
    induction l with
    | nil => exact Seeds.independent.mpr ⟨rfl,rfl⟩
    | cons u l ih => exact (Seeds.same u (a,l) (a,l) (a,l)).mpr ih
  let G : Graph :=
    ⟨⟨Σ j, (B j).val.Letter,fun x y z => compatible (letter x) (letter y) (letter z),
      fun x => diag _,fun x => (B x.1).val.mass x.2⟩, by
        obtain ⟨x,hx⟩ := (B i).property
        exact ⟨⟨i,x⟩,hx⟩⟩
  refine ⟨(A i).1.trans_le (M.lower V p i), G, ?_, ⟨letter,?_,fun _ _ _ h => h,?_⟩⟩
  · have hp : ∃ j, 0 < p j := ⟨i,(A i).1⟩
    let L : Tensor.Projection G.val (M.graph p hp).val (fun j => (B j).val) :=
      { map := fun j x => ⟨j,x⟩
        projects := fun _ _ _ _ _ _ h => project h
        within := fun j x y z h => (F j).lift x y z ((Seeds.same _ _ _ _).mp h)
        weights := fun _ _ => rfl }
    rw [M.eq V hp]
    apply V.quotient _ _ B L
    intro j
    change ((p j).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (A j).1.le]
    exact (hB j).1
  · exact fun x => fetch _ _ ((F x.1).member x.2)
  · exact fun x => (F x.1).wt x.2

def triple (a b c : List Entry) :=
  a.map (prepend (.A 0)) ++ b.map (prepend (.A 1)) ++ c.map (prepend (.A 2))

/-- The three subtrees are checked separately. Across subtrees only
triples of labels forbidden by the signed quotient need testing. -/
def separated (n : ℕ) (L : Fin 3 → List Entry) : Prop :=
  (∀ i, ∀ x ∈ L i, x.1 < 2^n) ∧
  ∀ i j k, ¬Ak 2 i j k → ∀ x ∈ L i, ∀ y ∈ L j, ∀ z ∈ L k,
    x.1 ||| y.1 ||| z.1 ≠ x.1 ^^^ y.1 ^^^ z.1

instance (n L) : Decidable (separated n L) := by unfold separated Ak; infer_instance

theorem project_triple {n : ℕ} {a b c : List Entry}
    (h : separated n ![a,b,c]) (ha : Seeds.Projects n a) (hb : Seeds.Projects n b)
    (hc : Seeds.Projects n c) : Seeds.Projects n (triple a b c) := by
  let L := ![a,b,c]
  have find (x : Entry) (hx : x ∈ triple a b c) :
      ∃ i, ∃ y ∈ L i, prepend (.A i) y = x := by
    simp only [triple,List.mem_append,List.mem_map] at hx
    rcases hx with (p | p) | p
    · exact ⟨0,p⟩
    · exact ⟨1,p⟩
    · exact ⟨2,p⟩
  have valid : ∀ i, Seeds.Projects n (L i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  intro x ax y ay z az hw
  obtain ⟨i,x,hx,rfl⟩ := find x ax
  obtain ⟨j,y,hy,rfl⟩ := find y ay
  obtain ⟨k,z,hz,rfl⟩ := find z az
  change Seeds.weak n x.1 y.1 z.1 at hw
  by_cases e : i = j ∧ j = k
  · obtain ⟨rfl,rfl⟩ := e
    exact (Seeds.same _ _ _ _).mpr (valid _ x hx y hy z hz hw)
  have ok : Ak 2 i j k := by
    by_contra h'
    exact h.2 i j k h' x hx y hy z hz
      ((Seeds.weak_mask (h.1 i x hx) (h.1 j y hy) (h.1 k z hz)).mp hw)
  simp [compatible,prepend,Seeds.descend,e,Seeds.branch,ok]

lemma priced.triple {s : List Entry} {z : ℝ}
    (A : priced V w l x) (B : priced V w r y) (C : priced V w s z) :
    priced V w (Schedule.triple l r s) (Target.A V x y z) := by
  refine priced.node Target.signed .A (fun h => Seeds.signed h)
    ![l,r,s] _ ![x,y,z] ?_ ?_
  · intro i e h
    fin_cases i
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
    · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · intro i
    fin_cases i
    · exact A
    · exact B
    · exact C

lemma priced.ordered (A : priced V w l x) (B : priced V w r y) :
    priced V w (merge true l r) (Target.S V x y) := by
  rw [Target.ordered_value _ _ _ B.1]
  exact A.sun B

def zeros (n m : ℕ) := (Finset.range n).filter fun j => ¬m.testBit j

lemma zeros_bit {n : ℕ} (m : ℕ) (j : Fin n) :
    bit j (zeros n m) = Seeds.bit m j := by
  simp [bit,zeros,Seeds.bit,j.isLt]
  cases m.testBit j <;> rfl

lemma zeros_sub (n m : ℕ) : zeros n m ⊆ Finset.range n := Finset.filter_subset _ _

def cubeWeight (n : ℕ) (v : ℕ → ℝ) (m : ℕ) := ∏ j ∈ zeros n m, v j

lemma cube_pos (n : ℕ) (v : ℕ → ℝ) (hv : ∀ i, 0 < v i) (m : ℕ) :
    0 < cubeWeight n v m := Finset.prod_pos fun i _ => hv i

lemma weight_eq (v : ℕ → ℝ) : weight v = cubeWeight 7 v := by
  funext m
  unfold weight cubeWeight zeros
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  cases h : m.testBit j <;> simp

theorem priced.cube {n : ℕ} {v : ℕ → ℝ} {t : ℝ} {entries : List Entry}
    (A : priced V (cubeWeight n v) entries t) (hv : ∀ j, 0 < v j)
    (good : Seeds.Projects n entries) :
    t ≤ ∏ j ∈ Finset.range n, Binary.s V (v j) := by
  obtain ⟨G,hG,f,hf,hw⟩ := Schedule.cube V v hv (Finset.range n)
  rw [← hG]
  refine Region.Has.bound A G (fun x => f (zeros n x.1)) ?_ (fun _ _ => hw _ (zeros_sub _ _))
  intro x y z hx hy hz h
  apply good _ hx _ hy _ hz
  intro i
  simpa only [zeros_bit] using
    hf _ _ _ (zeros_sub n _) (zeros_sub n _) (zeros_sub n _) h i

end Shannon.Schedule
