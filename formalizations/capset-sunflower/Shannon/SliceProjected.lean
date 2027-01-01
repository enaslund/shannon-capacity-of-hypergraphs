module

public import Shannon.SliceLayout

@[expose] public section

/-!
# A ternary comparison with two ordered coordinates

The first two arguments of the ternary price have a common weight.
A separate ordered factor replaces each of two sign orbits. The
remaining five trits have unit weights.
-/

noncomputable section
namespace Shannon.Axial.Slice.Projected
open Tensor Target Region
open scoped NNReal

def mass (v w m c : ℝ) (x : Letter) : ℝ≥0 :=
  (if x.1 = 0 then v.toNNReal else 1) *
  (if x.2.1 = 0 then w.toNNReal else 1) *
  (if x.2.2 5 = 0 then c.toNNReal else m.toNNReal)

variable {v w m c : ℝ}

def grid (v w m : ℝ) (hc : 0 < c) : Graph :=
  ⟨⟨Letter, weak, fun x => ⟨ordered.diag _, ordered.diag _, fun i => C3_diag _⟩, mass v w m c⟩,
    (1, 1, fun _ => 0), by simp [mass, Real.toNNReal_pos, hc]⟩

def display (v w m : ℝ) (hc : 0 < c) : Layout where
  grid := grid v w m hc
  down := id
  project := fun _ _ _ h => h
  act := move
  image := by intros; rfl
  reflects a x y z h := by
    refine ⟨h.1, h.2.1, fun j => ?_⟩
    have e := h.2.2 j
    simp only [move] at e
    by_cases hj : j = 0
    · simp only [hj, ite_true] at e
      subst j
      exact (show ∀ i j k a, C3 (i + a) (j + a) (k + a) → C3 i j k by
        unfold C3; decide) _ _ _ _ e
    simpa only [hj, ite_false] using e
  weight := by intros; rfl

private def line (m : ℝ) (hc : 0 < c) := ternary.graph ![m, m, c] ⟨2, hc⟩
private def ambient (v w m : ℝ) (hc : 0 < c) :=
  Signed.product (Signed.product (Binary.sun v) (Binary.sun w))
    (Signed.product (Seven.power 5) (line m hc))

private def guide (v w m : ℝ) (hc : 0 < c) :
    Weighted.Reading (grid v w m hc).val (ambient v w m hc).val where
  word x := ((x.1, x.2.1), (fun i : Fin 5 => x.2.2 i.castSucc), x.2.2 5 + 2)
  projects x y z h := by
    refine ⟨h.1.1, h.1.2, fun i => Fin.lastCases ?_ h.2.1 i⟩
    exact (show ∀ i j k, C3 (i + 2) (j + 2) (k + 2) → C3 i j k by
      unfold C3; decide) _ _ _ h.2.2
  weights x := by
    have e (a : Trit) : (line m hc).val.mass (a + 2) =
        if a = 0 then c.toNNReal else m.toNNReal := by
      fin_cases a <;> simp [line, Model.graph]
    change _ * (1 * (line m hc).val.mass (x.2.2 5 + 2)) = _
    rw [e, one_mul]
    rfl

theorem cost (V : Global cap) (v w m : ℝ) (hc : 0 < c) :
    V.val (grid v w m hc) ≤
      Binary.s V v * Binary.s V w * (capacity C3 ^ 5 * K V m m c) := by
  refine (V.transport _ _ (guide v w m hc)).trans ?_
  rw [ambient, V.multiply _ _ _ rfl, V.multiply _ _ _ rfl,
    V.multiply (Seven.power 5) (line m hc) (Signed.product (Seven.power 5) (line m hc)) rfl,
      K, ternary.eq V ⟨2, hc⟩]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Seven.power_bound V 5) (V.pos _).le)
    (mul_pos (V.pos _) (V.pos _)).le

abbrev Index := Fin 2 × Fin 2 × Fin 2

def key (s : Site) : Index :=
  ((letter s).1, (letter s).2.1, if (letter s).2.2 5 = 0 then 0 else 1)

def wt (v w m c : ℝ) (j : Index) :=
  (if j.1 = 0 then v else 1) * (if j.2.1 = 0 then w else 1) *
    if j.2.2 = 0 then c else m

def index (s : Site) := s.1 * 16384 + Ternary.index s.2

def Count (l : List ℕ) (n : Index → ℕ) :=
  ((sites l).map index).IsChain (· < ·) ∧ ∀ i, ((sites l).map key).count i = n i

private lemma value (V : Global cap) (hv : 0 < v) (hw : 0 < w) (hm : 0 < m) (hc : 0 < c)
    {l : List ℕ} {n : Index → ℕ} (h : Count l n) (hf : Layout.Free l)
    {u : ℝ} (hu : 0 < u) (e : (∑ i, (n i : ℝ) * wt v w m c i) = u) :
    (display v w m hc).On V l u := by
  have em : (fun s => ((grid v w m hc).val.mass (letter s) : ℝ)) =
      fun s => wt v w m c (key s) := by
    funext s
    change (mass v w m c (letter s) : ℝ) = _
    by_cases i : (letter s).1 = 0 <;> by_cases j : (letter s).2.1 = 0 <;>
      by_cases k : (letter s).2.2 5 = 0 <;>
      simp [mass, wt, key, i, j, k, Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ hw.le,
        Real.coe_toNNReal _ hm.le, Real.coe_toNNReal _ hc.le]
  have he : ((sites l).map fun s => ((grid v w m hc).val.mass (letter s) : ℝ)).sum = u := by
    rw [em, tally]
    simpa only [h.2] using e
  rw [← he] at hu ⊢
  exact Region.independent (G := grid v w m hc) V (List.Nodup.of_map index h.1.pairwise.nodup)
    (fun s hs => ⟨s, hs, rfl⟩)
    (fun _ x _ y _ z => Layout.only hf x y z) hu

private def center : Index → ℕ := fun ⟨a, b, t⟩ =>
  if t = 0 then 0 else ![![2, 0], ![0, 16]] a b

private def plain (i : Role) : Index → ℕ := fun ⟨a, b, t⟩ =>
  if t = 0 then (if wide i then ![![1, 8], ![8, 8]] else ![![0, 8], ![8, 0]]) a b
  else ![![48, 32], ![32, 64]] a b

private def marked : Index → ℕ := fun ⟨a, b, t⟩ =>
  if t = 0 then ![![1, 0], ![0, 8]] a b else ![![24, 48], ![48, 32]] a b

private theorem size_center : Count [0] center := by
  unfold Count; simp only [Prod.forall]; decide +kernel

private theorem size_ordinary : ∀ i, Count (ordinary i) (plain i) := by
  unfold Count; simp only [Prod.forall]; decide +kernel

private theorem size_marks : ∀ i, Count (marks i) marked := by
  unfold Count; simp only [Prod.forall]; decide +kernel

def base (v w : ℝ) := 8 + v * w

def upper (v w m c : ℝ) (i : Role) :=
  m * (64 + 32 * (v + w) + 48 * v * w) + 8 * c * (v + w) + if wide i then c * base v w else 0

def lower (v w m c : ℝ) := m * (32 + 48 * (v + w) + 24 * v * w) + c * base v w

theorem start (V : Global cap) (hv : 0 < v) (hw : 0 < w) (hm : 0 < m) (hc : 0 < c) :
    Fit V (Binary.s V v * Binary.s V w * (capacity C3 ^ 5 * K V m m c))
      (fun i => if i = 0 then 2 * m * base v w else S V (upper v w m c i) (lower v w m c)) := by
  apply (display v w m hc).fit V (m := fun _ => lower v w m c) (cost V _ _ _ hc)
  · apply value V hv hw hm hc size_center Layout.free_center (by unfold base; positivity)
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, center, wt, base]; ring
  · intro i
    apply value V hv hw hm hc (size_ordinary i) (Layout.free_ordinary i)
      (by unfold upper base; split <;> positivity)
    cases h : wide i <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, plain, wt, upper, h, base] <;> ring
  · intro i
    have H := value V hv hw hm hc (size_marks i) (Layout.free_marks i)
      (u := lower v w m c) (by unfold lower base; positivity)
      (by simp [Fintype.sum_prod_type, Fin.sum_univ_two, marked, wt, lower, base]; ring)
    exact H.weaken (fun _ h => (display v w m hc).subset h (by simp; grind))

end Shannon.Axial.Slice.Projected
