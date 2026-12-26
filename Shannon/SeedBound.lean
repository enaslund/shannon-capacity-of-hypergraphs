module

public import Shannon.Inputs
public import Shannon.Cube

@[expose] public section

/-!
# Weighted six- and seven-coordinate seeds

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

lemma price_root {ι : Type} [Fintype ι] (M : Model ι) (root : ι → Choice)
    (project : ∀ {i j k : ι} {x y z : Entry},
      compatible (prepend (root i) x) (prepend (root j) y) (prepend (root k) z) → M.H i j k)
    (paths : ι → List Entry) (entries : List Entry) (p : ι → ℝ)
    (fetch : ∀ i, ∀ e ∈ paths i, prepend (root i) e ∈ entries)
    (A : ∀ i, priced V w (paths i) (p i))
    (G : Graph) (f : ℕ → G.val.Letter)
    (test : ∀ x ∈ entries, ∀ y ∈ entries, ∀ z ∈ entries,
      G.val.H (f x.1) (f y.1) (f z.1) → compatible x y z)
    (wt : ∀ x ∈ entries, (G.val.mass (f x.1) : ℝ) = w x.1) :
    M.price V p ≤ V.val G := by
  refine Region.quotient M A G (fun e => f e.1) ?_ ?_ ?_
  · intro i j k x y z hx hy hz h
    exact project (test _ (fetch i x hx) _ (fetch j y hy) _ (fetch k z hz) h)
  · intro i x y z hx hy hz h
    exact (Seeds.same _ _ _ _).mp
      (test _ (fetch i x hx) _ (fetch i y hy) _ (fetch i z hz) h)
  · exact fun i x hx => wt (prepend (root i) x) (fetch i x hx)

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

private theorem close_cube {ι : Type} [Fintype ι] (n : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 0 < v j)
    (M : Model ι) (root : ι → Choice)
    (project : ∀ {i j k : ι} {x y z : Entry},
      compatible (prepend (root i) x) (prepend (root j) y) (prepend (root k) z) → M.H i j k)
    (paths : ι → List Entry) (entries : List Entry) (p : ι → ℝ)
    (fetch : ∀ i, ∀ e ∈ paths i, prepend (root i) e ∈ entries)
    (good : Seeds.Projects n entries)
    (A : ∀ i, priced V (cubeWeight n v) (paths i) (p i)) :
    M.price V p ≤ ∏ j ∈ Finset.range n, Binary.s V (v j) := by
  obtain ⟨G,hG,f,hf,hw⟩ := cube V v hv (Finset.range n)
  rw [← hG]
  refine price_root V M root project paths entries p fetch A G (fun m => f (zeros n m)) ?_
    (fun _ _ => hw _ (zeros_sub _ _))
  intro x hx y hy z hz h
  apply good _ hx _ hy _ hz
  intro i
  simpa only [zeros_bit] using
    hf _ _ _ (zeros_sub n _) (zeros_sub n _) (zeros_sub n _) h i

private def sixRows : Fin 5 → List ℕ :=
  ![[62,61,59,55,47,31],[63],[0],Seeds.third.map (fun i => 63 ^^^ i),Seeds.third]

private def sixTree : Fin 4 → List Entry :=
  ![merge true (row [] (sixRows 0)) (row [] (sixRows 1)),
    row [] (sixRows 2),row [] (sixRows 3),row [] (sixRows 4)]

private lemma six_fetch : ∀ i, ∀ e ∈ sixTree i,
    prepend (.shell i) e ∈ Seeds.six := by decide +kernel

private lemma six_leaf (t : ℝ) (ht : 0 < t) (l : List ℕ) (r : ℕ)
    (hn : l ≠ []) (hd : l.Nodup) (hr : ∀ i ∈ l, (zeros 6 i).card = r) :
    priced V (cubeWeight 6 (fun _ => t)) (row [] l) (l.length * t^r) := by
  have h := price_row V l (cube_pos 6 (fun _ => t) (fun _ => ht)) hn hd
  have e : l.map (cubeWeight 6 (fun _ => t)) = l.map (fun _ => t^r) := by
    apply List.map_congr_left
    intro i hi
    simp [cubeWeight,hr i hi]
  simpa [e] using h

theorem seedSix (t : ℝ) (ht : 0 < t) :
    shellCost V (Binary.S V (6*t) 1) (t^6) (10*t^3) ≤ Binary.s V t ^ 6 := by
  have prices : ∀ i, priced V (cubeWeight 6 (fun _ => t)) (row [] (sixRows i))
      (![6*t,1,t^6,10*t^3,10*t^3] i) := by
    intro i
    fin_cases i
    · simpa [sixRows] using six_leaf V t ht (sixRows 0) 1 (by decide) (by decide) (by decide)
    · simpa [sixRows] using six_leaf V t ht (sixRows 1) 0 (by decide) (by decide) (by decide)
    · simpa [sixRows] using six_leaf V t ht (sixRows 2) 6 (by decide) (by decide) (by decide)
    · simpa [sixRows,Seeds.third] using six_leaf V t ht (sixRows 3) 3
        (by decide) (by decide) (by decide)
    · simpa [sixRows,Seeds.third] using six_leaf V t ht (sixRows 4) 3
        (by decide) (by decide) (by decide)
  have h := close_cube V 6 (fun _ => t) (fun _ => ht) shell .shell
    (fun h => Seeds.four_roles h) sixTree Seeds.six
    ![Binary.S V (6*t) 1,t^6,10*t^3,10*t^3] six_fetch Seeds.six_projection (by
      intro i
      fin_cases i
      · exact (prices 0).sun (prices 1)
      · exact prices 2
      · exact prices 3
      · exact prices 4)
  simpa [shellCost] using h

private def sevenLeaf (i : Fin 10) := row [] (sevenRows i)

private def sevenTree : Fin 3 → List Entry :=
  ![merge true (sevenLeaf 0) (sevenLeaf 7),
    merge true (sevenLeaf 1) (merge false (sevenLeaf 8) (merge true (sevenLeaf 2) (sevenLeaf 3))),
    merge true (sevenLeaf 4) (merge false (sevenLeaf 9) (merge true (sevenLeaf 5) (sevenLeaf 6)))]

private lemma seven_fetch : ∀ i, ∀ e ∈ sevenTree i,
    prepend (.A i) e ∈ Seeds.seven := by decide +kernel

theorem seedSeven (v : ℕ → ℝ) (hv : ∀ j, 0 < v j) :
    0 < sevenA V v ∧ 0 < sevenB V v ∧ 0 < sevenC V v ∧
    signedCost V (sevenA V v) (sevenB V v) (sevenC V v) ≤
      ∏ j ∈ Finset.range 7, Binary.s V (v j) := by
  have valid : ∀ i, sevenRows i ≠ [] ∧ (sevenRows i).Nodup := by decide +kernel
  have P (i : Fin 10) :
      priced V (cubeWeight 7 v) (sevenLeaf i) (rowMass v (sevenRows i)) := by
    rw [rowMass,weight_eq]
    exact price_row V _ (cube_pos _ _ hv) (valid i).1 (valid i).2
  have A : priced V (cubeWeight 7 v) (sevenTree 0) (sevenA V v) := (P 0).sun (P 7)
  have B : priced V (cubeWeight 7 v) (sevenTree 1) (sevenB V v) :=
    (P 1).sun ((P 8).add ((P 2).sun (P 3)))
  have C : priced V (cubeWeight 7 v) (sevenTree 2) (sevenC V v) :=
    (P 4).sun ((P 9).add ((P 5).sun (P 6)))
  refine ⟨A.1,B.1,C.1,?_⟩
  apply close_cube V 7 v hv Target.signed .A (fun h => Seeds.signed h)
    sevenTree Seeds.seven _ seven_fetch Seeds.seven_projection
  intro i
  fin_cases i
  · exact A
  · exact B
  · exact C

end Shannon.Schedule
