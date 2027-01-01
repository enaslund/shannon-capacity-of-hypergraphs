module

public import Shannon.AxialTable
public import Shannon.Contacts

@[expose] public section

/-!
# Initial supports for the two directions

Start with the six ternary coordinates and one binary coordinate in
`AxialWords`. A role chooses a list of labels. Translating the first two
ternary coordinates gives the corresponding part of the construction.

* `initial` tests weak triples of these parts. Only the sum of the three
  shifts matters, so we can move shifts onto copies of the center.
* `initial_priced` proves the seven lower bounds in `prices` by combining
  the lists of words along a tree of binary and ternary quotients.
-/

noncomputable section
namespace Shannon.Axial.Base
open Tensor Target FiniteTree
open scoped NNReal
open Ternary (digit)
open Words (leaves bit crossing)

def table : ArmTable where
  rows := leaves
  test := crossing
  valid := Words.wellformed
  pad := Words.last_zero
  pairs := Words.all_pairs
  distinct := Words.distinct
  proper := Words.proper

abbrev Listed := table.Listed
abbrev slice := table.slice
private abbrev frame {v : ℝ} (hv : 0 < v) := table.frame hv

lemma checked {i j k : ℕ} {x y z : Ternary.Word}
    (hx : Listed i x) (hy : Listed j y) (hz : Listed k z)
    (hb : S2 (bit i) (bit j) (bit k)) (h : ∀ t, C3 (point x t) (point y t) (point z t)) :
    crossing i j k = true ∨ (i = j ∧ j = k ∧ x = y ∧ y = z) :=
  table.checked hx hy hz hb h

variable {v : ℝ}

private def offset : Fin 5 → Shift := ![0, (1, 0), (2, 0), (0, 1), (0, 2)]

def ordinary (j : ℕ) (extra : Bool) : List ℕ :=
  [j, j + 1, j + 20, j + 21, j + 22, j + 23] ++ (if extra then [j + 24] else []) ++
    [j + 10, j + 11, j + 12, j + 13, j + 14]

def marked (j : ℕ) := [j, j + 1, j + 10, j + 11, j + 12, j + 13, j + 14]

def nested := [1200, 1201, 1210, 1211, 1220, 1221, 1222, 1223, 1224,
    1212, 1213, 1230, 1231, 1232, 1233, 1234, 1214, 1215]

/-- The center has five translates. Every other role keeps its labels. -/
def labels (i : Role) (a : Fin 5) : List ℕ :=
  ![[2 * a.val, 2 * a.val + 1],
    ordinary 1000 false ++ marked 1100,
    ordinary 1000 false ++ nested,
    ordinary 1000 true ++ marked 1100,
    ordinary 2000 false ++ marked 2100,
    ordinary 2000 true ++ marked 2100,
    ordinary 2000 false ++ marked 2100] i

def member (i : Role) (a : Shift) (x : Letter) :=
  ∃ l ∈ labels i 0, ∃ w, Listed l w ∧ x = (bit l, move a (point w))

private lemma center : ∀ r ∈ leaves, r.1 ∈ labels 0 0 → ∀ w ∈ r.2,
    point w 0 = 0 ∧ ∀ a : Fin 5, ∃ s ∈ leaves, s.1 ∈ labels 0 a ∧ bit s.1 = bit r.1 ∧
      ∃ u ∈ s.2, ∀ k, point u k = move (offset a) (point w) k := by decide +kernel

private lemma locate {i : Role} {d : Fin 5} {w : Ternary.Word} {l : ℕ}
    (hl : l ∈ labels i 0) (hx : Listed l w) (hd : i = 0 ∨ d = 0) :
    ∃ m ∈ labels i d, ∃ u, Listed m u ∧ bit m = bit l ∧ point u = move (offset d) (point w) := by
  rcases hd with rfl | rfl
  · obtain ⟨xs, hx, hw⟩ := hx
    obtain ⟨⟨m, ys⟩, hm, he, eb, u, hu, eq⟩ := (center (l, xs) hx hl w hw).2 d
    exact ⟨m, he, u, ⟨ys, hm, hu⟩, eb, funext eq⟩
  · exact ⟨l, hl, w, hx, rfl, by funext k; simp [move, offset]⟩

/-- For each forbidden triple, distribute its total shift among the centers.
The finite check only needs to look at the resulting triples of labels. -/
private theorem exclusions : ∀ i j k d, allow i j k d = false → ¬(i = 0 ∧ j = 0 ∧ k = 0) →
    ∃ a b c : Fin 5, (i = 0 ∨ a = 0) ∧ (j = 0 ∨ b = 0) ∧ (k = 0 ∨ c = 0) ∧
      offset a + offset b + offset c = d ∧
      ∀ x ∈ labels i a, ∀ y ∈ labels j b, ∀ z ∈ labels k c,
        crossing x y z = false ∧ ¬(x = y ∧ y = z) := by
  simp only [Prod.forall]
  decide +kernel

def initial (v : ℝ) : Supports (graph v) where
  part := member
  test := by
    rintro i j k a b c _ _ _ ⟨l, hl, x, hx, rfl⟩ ⟨m, hm, y, hy, rfl⟩ ⟨n, hn, z, hz, rfl⟩ h
    change S2 (bit l) (bit m) (bit n) ∧
      ∀ t, C3 (move a (point x) t) (move b (point y) t)
        (move c (point z) t) at h
    by_cases ht : i = 0 ∧ j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl, rfl⟩ := ht
      have plane {i w} (hl : i ∈ labels 0 0) (hw : Listed i w) : point w 0 = 0 := by
        obtain ⟨xs, hi, hx⟩ := hw
        exact (center (i, xs) hi hl w hx).1
      have e : (a + b + c).1 = 0 := by
        simpa [move, C3, plane hl hx, plane hm hy, plane hn hz] using h.2 0
      have e' : a + b + c ≠ (1, 1) := fun eq => by rw [eq] at e; contradiction
      simpa [allow, banned] using e'
    by_contra! bad
    obtain ⟨d, e, f, hd, he, hf, eq, ban⟩ := exclusions i j k (a + b + c) (by simpa using bad) ht
    obtain ⟨u, pu, r, hr, bu, er⟩ := locate hl hx hd
    obtain ⟨w, pw, s, hs, bw, es⟩ := locate hm hy he
    obtain ⟨o, po, t, ht', bo, et⟩ := locate hn hz hf
    have hc := checked hr hs ht' (by rw [bu, bw, bo]; exact h.1)
      (by rw [er, es, et]; exact relocate h.2 eq)
    obtain ⟨no, ne⟩ := ban u pu w pw o po
    rw [no] at hc
    exact ne (hc.elim (by simp) (fun h => ⟨h.1, h.2.1⟩))

variable (hv : 0 < v) (V : Global cap)

/-- The two labels differ at the ordered position. The finite hypotheses
of this lemma and the next two are checked on each use. -/
private lemma together (i j a b : ℕ) (ha : 0 < a := by decide) (hb : 0 < b := by decide)
    (h : (i, a) ∈ leaves.map (fun r => (r.1, r.2.length)) ∧
      (j, b) ∈ leaves.map (fun r => (r.1, r.2.length)) ∧ bit i = 1 ∧ bit j = 0 ∧
      Fits crossing Seven.sumModel ![[i], [j]] := by
        rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel) :
    Bound V (frame hv) [i, j] (a + b * v) := by
  obtain ⟨hi, hj, ei, ej, f⟩ := h
  have c := table.count hv V i a ha hi
  have d := table.count hv V j b hb hj
  simp only [ei, ej, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_one] at c d
  exact sum_node (by positivity) (by positivity) f c d

private lemma tips (i n : ℕ) (hn : 0 < n := by decide)
    (h : (i, n) ∈ leaves.map (fun r => (r.1, r.2.length)) ∧ bit i = 1 :=
      by rw [Words.sizes]; decide) :
    Bound V (frame hv) [i] n := by
  simpa [h.2] using table.count hv V i n hn h.1

def terminal (a b : ℝ) := K V a a b

lemma terminal_pos {a b : ℝ} (ha : 0 < a) : 0 < terminal V a b :=
  ha.trans_le (ternary.lower V ![a, a, b] 0)

private lemma colored (i a b c : ℕ)
    (ha : 0 < a := by decide) (hb : 0 < b := by decide) (hc : 0 < c := by decide)
    (h : ∀ j ∈ [i, i + 2], (j, a) ∈ leaves.map (fun r => (r.1, r.2.length)) ∧
      (j + 1, b) ∈ leaves.map (fun r => (r.1, r.2.length)) ∧ bit j = 1 ∧ bit (j + 1) = 0 ∧
      Fits crossing Seven.sumModel ![[j], [j + 1]] := by
        rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
    (ht : (i + 4, c) ∈ leaves.map (fun r => (r.1, r.2.length)) ∧ bit (i + 4) = 1 := by
      rw [Words.sizes]; decide)
    (f : Fits crossing ternary ![[i, i + 1], [i + 2, i + 3], [i + 4]] := by
      unfold Fits ternary C3; decide +kernel) :
    Bound V (frame hv) [i, i + 1, i + 2, i + 3, i + 4] (terminal V (a + b * v) c) :=
  three_node ternary (by positivity) f
    (together hv V i (i + 1) a b ha hb (h _ (by simp : i ∈ [i, i + 2])))
    (together hv V (i + 2) (i + 3) a b ha hb (h _ (by simp : i + 2 ∈ [i, i + 2])))
    (tips hv V (i + 4) c hc ht)

private lemma add {a b : ℝ} {l r}
    (hl : Bound V (frame hv) l a) (hr : Bound V (frame hv) r b)
    (ha : 0 < a) (hb : 0 < b) (f : Fits crossing Seven.sumModel ![l, r] :=
      by unfold Fits Seven.sumModel; decide +kernel) :
    Bound V (frame hv) (l ++ r) (a + b) := sum_node ha hb.le f hl hr

/-- Roles in order are the center, P, P with the extra marked tips,
P with the extra ordinary tips, Q, Q with the extra ordinary tips, and a copy of Q. -/
def prices (v : ℝ) : Role → ℝ :=
  let z := terminal V (8 + 12 * v) 4
  let u := 48 + 40 * v + z
  let w := 32 + 16 * v + 2 * z
  let a := 40 + 20 * v + terminal V (12 + 14 * v) 6
  let b := 56 + 32 * v + terminal V (4 + 8 * v) 2
  let c := 32 + 16 * v + terminal V (12 + 8 * v + terminal V (2 + 4 * v) 1) (4 + 2 * v)
  ![8 + 2 * v, S V u a, S V u c, S V w a, S V u b, S V w b, S V u b]

/-- Without the extra tips the second set of endpoints adds independently. -/
private lemma ordinary_bounds (left : Bool) :
    let j := if left then 1000 else 2000
    Bound V (frame hv) (ordinary j false) (48 + 40 * v + terminal V (8 + 12 * v) 4) ∧
    Bound V (frame hv) (ordinary j true) (32 + 16 * v + 2 * terminal V (8 + 12 * v) 4) ∧
    Bound V (frame hv) ([j, j + 1] ++ [j + 10, j + 11, j + 12, j + 13, j + 14])
      (32 + 16 * v + terminal V (8 + 12 * v) 4) ∧
    Bound V (frame hv) [j + 20, j + 21] (8 + 12 * v) ∧
    Bound V (frame hv) [j + 22, j + 23] (8 + 12 * v) := by
  cases left <;> intro j
  all_goals
    have s := together hv V j (j + 1) 32 16
    have x := together hv V (j + 20) (j + 21) 8 12
    have y := together hv V (j + 22) (j + 23) 8 12
    have z := colored hv V (j + 10) 8 12 4
    have w := colored hv V (j + 20) 8 12 4
    norm_num at s x y z w
    have hz : 0 < terminal V (8 + 12 * v) 4 := terminal_pos V (by positivity)
    have s₁ := add hv V s x (by positivity) (by positivity)
    have s₂ := add hv V s₁ y (by positivity) (by positivity)
    have a := add hv V s₂ z (by positivity) hz
    have s₃ := add hv V s w (by positivity) hz
    have b := add hv V s₃ z (by positivity) hz
    rw [show 32 + 16 * v + (8 + 12 * v) + (8 + 12 * v) = 48 + 40 * v by ring] at a
    rw [add_assoc (32 + 16 * v), ← two_mul] at b
    exact ⟨a, b, add hv V s z (by positivity) hz, x, y⟩

/-- Each of the two outer heavy colors contains its own inner terminal. -/
private lemma nested_bound :
    Bound V (frame hv) nested
      (32 + 16 * v + terminal V (12 + 8 * v + terminal V (2 + 4 * v) 1) (4 + 2 * v)) := by
  have s := together hv V 1200 1201 32 16
  have x := together hv V 1210 1211 12 8
  have y := together hv V 1212 1213 12 8
  have z := together hv V 1214 1215 4 2
  have a := colored hv V 1220 2 4 1
  have b := colored hv V 1230 2 4 1
  norm_num at s x y z a b
  have hi : 0 < terminal V (2 + 4 * v) 1 := terminal_pos V (by positivity)
  have p := add hv V x a (by positivity) hi
  have q := add hv V y b (by positivity) hi
  have h : 0 < 12 + 8 * v + terminal V (2 + 4 * v) 1 := by positivity
  have m := three_node ternary h
    (by change Fits crossing _ _; unfold Fits ternary C3; decide +kernel) p q z
  exact add hv V s m (by positivity) (terminal_pos V h)

private theorem first_mark :
    Bound V (frame hv) (marked 1100) (40 + 20 * v + terminal V (12 + 14 * v) 6) := by
  have s := together hv V 1100 1101 40 20
  have x := colored hv V 1110 12 14 6
  norm_num at s x
  exact add hv V s x (by positivity) (terminal_pos V (by positivity))

/-- The seven parts used when the extra sites are present.
Labels 1024 occur on two different ordered masks. -/
def pieces : Fin 7 → List ℕ :=
  ![[1000, 1001, 1010, 1011, 1012, 1013, 1014], [1020, 1021], [1022, 1023],
    [1024], marked 1100, [1024], [2014, 5]]

include hv in
theorem portions (i : Fin 7) :
    Region.Has V (host (graph v)) (slice (pieces i))
      (![32 + 16 * v + terminal V (8 + 12 * v) 4, 8 + 12 * v, 8 + 12 * v, 4,
          40 + 20 * v + terminal V (12 + 14 * v) 6, 4, 4 + 2 * v] i) := by
  obtain ⟨_, _, h, a, b⟩ := ordinary_bounds hv V true
  have k := tips hv V 1024 4
  have z := together hv V 2014 5 4 2
  norm_num at k z
  have u := terminal_pos V (by positivity : 0 < 8 + 12 * v) (b := 4)
  have m := terminal_pos V (by positivity : 0 < 12 + 14 * v) (b := 6)
  fin_cases i
  · exact table.inside hv V (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; positivity) h
  · exact table.inside hv V (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; positivity) a
  · exact table.inside hv V (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; positivity) b
  · exact table.inside hv V (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]) k
  · exact table.inside hv V (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; positivity)
      (first_mark hv V)
  · exact table.inside hv V (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]) k
  · exact table.inside hv V (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; positivity) z

private theorem tree (i : Role) :
    Bound V (frame hv) (labels i 0) (prices V v i) := by
  obtain ⟨u, w, _⟩ := ordinary_bounds hv V true
  obtain ⟨u', w', _⟩ := ordinary_bounds hv V false
  have c := nested_bound hv V
  have d := together hv V 0 1 8 2
  have t := together hv V 2100 2101 56 32
  have y := colored hv V 2110 4 8 2
  norm_num at d t y
  have a := first_mark hv V
  have b := add hv V t y (by positivity) (terminal_pos V (by positivity))
  have hz : 0 < terminal V (8 + 12 * v) 4 := terminal_pos V (by positivity)
  have hu : 0 < 48 + 40 * v + terminal V (8 + 12 * v) 4 := by positivity
  have hw : 0 < 32 + 16 * v + 2 * terminal V (8 + 12 * v) 4 := by positivity
  fin_cases i
  · exact d
  · exact two_node ordered hu
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) u a
  · exact two_node ordered hu
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) u c
  · exact two_node ordered hw
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) w a
  · exact two_node ordered hu
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) u' b
  · exact two_node ordered hw
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) w' b
  · exact two_node ordered hu
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) u' b

include hv in
/-- Translating a whole part preserves its value, since three equal shifts sum to zero. -/
theorem initial_priced : Priced (initial v) V (prices V v) := by
  intro i a
  obtain ⟨W, h⟩ := tree hv V i
  have hpos : 0 < prices V v i := by
    have hx : 0 < terminal V (12 + 14 * v) 6 := terminal_pos V (by positivity)
    have hy : 0 < terminal V (4 + 8 * v) 2 := terminal_pos V (by positivity)
    have hi : 0 < terminal V (2 + 4 * v) 1 := terminal_pos V (by positivity)
    have hz : 0 < terminal V (12 + 8 * v + terminal V (2 + 4 * v) 1) (4 + 2 * v) :=
      terminal_pos V (by positivity)
    fin_cases i <;> simp [prices]
    all_goals first | positivity | apply sp; positivity
  refine ⟨hpos, W.graph, h, ⟨fun j => (bit (W.word j).1, move a (point (W.word j).2)),
    ?_, ?_, fun _ => rfl⟩⟩
  · intro j
    obtain ⟨xs, hxs, hw⟩ := W.listed j
    obtain ⟨e, m⟩ := table.untag hxs hw
    exact ⟨_, W.tags j, _, m, by rw [e]; rfl⟩
  · intro j k l he
    exact ⟨he.1, unmove a (x := point (W.word j).2) (y := point (W.word k).2)
      (z := point (W.word l).2) he.2⟩

/-- The extra ordered position contributes a factor 1/y at a contact (x,y). -/
theorem cost (t : Contact V) :
    V.val (graph t.v) ≤ capacity C3 ^ 6 / t.y := by
  rw [graph, V.multiply (Binary.sun t.v) (Seven.power 6) _ rfl]
  change Binary.s V t.v * _ ≤ _
  rw [t.bill, one_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Seven.power_bound V 6) (inv_nonneg.mpr t.yp.le)

end Shannon.Axial.Base
