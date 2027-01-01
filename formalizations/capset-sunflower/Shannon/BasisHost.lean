module

public import Shannon.AxialIteration
public import Shannon.RegionNode

@[expose] public section

/-!
# Two weighted coordinates in the seven-trit construction

Retain the two directions of translation. Write the other five digits as
`d₂,...,d₆`. Weight the zero classes of both forms `d₂ ± (d₃-d₄-d₅+d₆)`.
The two forms, together with the digits other than `d₂,d₃`, determine a
weak reading. Forgetting the sign of `d₂` recovers the tested six-trit
construction, including its extra ordinary and marked points.
-/

noncomputable section
namespace Shannon.Axial.Basis
open Tensor Target Region
open scoped NNReal
open Words (bit crossing leaves)
open Base (Listed)

abbrev Letter := Trit × (Fin 6 → Trit)

def skew (x : Letter) := x.2 2 - x.2 3 - x.2 4 + x.2 5
def first (x : Letter) := x.1 + skew x
def second (x : Letter) := x.1 - skew x

def weak (x y z : Letter) := C3 x.1 y.1 z.1 ∧ ∀ i, C3 (x.2 i) (y.2 i) (z.2 i)

def mass (t : ℝ) (x : Letter) : ℝ≥0 :=
  (if first x = 0 then t.toNNReal else 1) * (if second x = 0 then t.toNNReal else 1)

def grid (t : ℝ) : Graph :=
  ⟨⟨Letter, weak, fun _ => ⟨C3_diag _, fun _ => C3_diag _⟩, mass t⟩,
    (1, fun _ => 0), by change 0 < (1 : ℝ≥0) * 1; exact mul_pos zero_lt_one zero_lt_one⟩

private def kept : Fin 5 → Fin 6 := ![0, 1, 3, 4, 5]
private def line (t : ℝ) := ternary.graph ![1, 1, t] ⟨0, zero_lt_one⟩
private def hostPair (t : ℝ) :=
  Signed.product (Signed.product (line t) (line t)) (Seven.power 5)

private lemma recover {x y z : Letter}
    (h : C3 (first x + 2) (first y + 2) (first z + 2))
    (k : C3 (second x + 2) (second y + 2) (second z + 2))
    (d : ∀ i, C3 (x.2 (kept i)) (y.2 (kept i)) (z.2 (kept i))) : weak x y z := by
  have p : C3 x.1 y.1 z.1 ∧ C3 (skew x) (skew y) (skew z) :=
    (show ∀ a b c u v w, C3 (a + u + 2) (b + v + 2) (c + w + 2) →
      C3 (a - u + 2) (b - v + 2) (c - w + 2) → C3 a b c ∧ C3 u v w by unfold C3; decide +kernel)
      _ _ _ _ _ _ h k
  have h₂ : C3 (x.2 2) (y.2 2) (z.2 2) := by
    unfold C3 at *
    calc
      _ = (skew x + skew y + skew z) +
        (x.2 (kept 2) + y.2 (kept 2) + z.2 (kept 2)) +
        (x.2 (kept 3) + y.2 (kept 3) + z.2 (kept 3)) -
        (x.2 (kept 4) + y.2 (kept 4) + z.2 (kept 4)) := by
          simp [skew, kept]
          abel
      _ = 0 := by rw [p.2, d 2, d 3, d 4]; rfl
  refine ⟨p.1, fun i => ?_⟩
  fin_cases i
  · exact d 0
  · exact d 1
  · exact h₂
  · exact d 2
  · exact d 3
  · exact d 4

private def reading (t : ℝ) : Weighted.Reading (grid t).val (hostPair t).val where
  word x := ((first x + 2, second x + 2), x.2 ∘ kept)
  projects _ _ _ h := recover h.1.1 h.1.2 h.2
  weights x := by
    have e (s : Trit) : (line t).val.mass (s + 2) = if s = 0 then t.toNNReal else 1 := by
      fin_cases s <;> simp [line, Model.graph]
    change (line t).val.mass (first x + 2) * (line t).val.mass (second x + 2) * 1 = _
    rw [e, e, mul_one]
    rfl

theorem cost (V : Global cap) (t : ℝ) :
    V.val (grid t) ≤ K V 1 1 t ^ 2 * capacity C3 ^ 5 := by
  refine (V.transport _ _ (reading t)).trans ?_
  rw [hostPair, V.multiply _ _ _ rfl, V.multiply _ _ _ rfl, pow_two, K,
    ternary.eq V ⟨0, zero_lt_one⟩]
  exact mul_le_mul_of_nonneg_left (Seven.power_bound V 5) (mul_nonneg (V.pos _).le (V.pos _).le)

def fold (t : Trit) : Fin 2 := if t = 0 then 1 else 0

def project (x : Letter) : Base.Letter := (fold x.1, x.2)

lemma binary {x y z} (h : weak x y z) :
    S2 (project x).1 (project y).1 (project z).1 :=
  (show ∀ i j k, C3 i j k → S2 (fold i) (fold j) (fold k) by
    unfold S2 C3 fold; decide) _ _ _ h.1

def supports (t : ℝ) : Supports (grid t) where
  part i d x := (Base.initial 1).part i d (project x)
  test := fun hx hy hz h => (Base.initial 1).test hx hy hz ⟨binary h, h.2⟩

abbrev Site := ℕ × Ternary.Word × Trit

def sites (l : List ℕ) : List Site :=
  leaves.flatMap fun r => if r.1 ∈ l then r.2.flatMap fun w =>
    (if bit r.1 = 0 then [1, 2] else [0] : List Trit).map (fun t => (r.1, w, t))
    else []

def letter (s : Site) : Letter :=
  (s.2.2, Base.point s.2.1)

lemma listed {l : List ℕ} {s : Site} (hs : s ∈ sites l) :
    s.1 ∈ l ∧ Listed s.1 s.2.1 ∧ project (letter s) = (bit s.1, Base.point s.2.1) := by
  obtain ⟨⟨i, xs⟩, hx, h⟩ := List.mem_flatMap.mp hs
  split at h
  next hi =>
    obtain ⟨w, hw, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ht
    refine ⟨hi, ⟨xs, hx, hw⟩, Prod.ext ?_ rfl⟩
    exact (show ∀ (u : Fin 2), ∀ d ∈ (if u = 0 then [1, 2] else [0] : List Trit), fold d = u by
      decide) _ _ ht'
  · contradiction

lemma read {l m n : List ℕ} {r s t : Site}
    (hr : r ∈ sites l) (hs : s ∈ sites m) (ht : t ∈ sites n)
    (h : weak (letter r) (letter s) (letter t)) :
    crossing r.1 s.1 t.1 = true ∨ (r = s ∧ s = t) := by
  obtain ⟨_, hx, ex⟩ := listed hr
  obtain ⟨_, hy, ey⟩ := listed hs
  obtain ⟨_, hz, ez⟩ := listed ht
  have hw : (Base.graph 1).val.H (project (letter r)) (project (letter s))
      (project (letter t)) := ⟨binary h, h.2⟩
  rw [ex, ey, ez] at hw
  rcases Base.checked hx hy hz hw.1 hw.2 with hc | ⟨e₁, e₂, e₃, e₄⟩
  · exact Or.inl hc
  have f : fold (letter r).1 = bit r.1 := congrArg Prod.fst ex
  have g : fold (letter s).1 = bit s.1 := congrArg Prod.fst ey
  have k : fold (letter t).1 = bit t.1 := congrArg Prod.fst ez
  obtain ⟨e₅, e₆⟩ :=
    (show ∀ i j k, C3 i j k → fold i = fold j → fold j = fold k → i = j ∧ j = k by
      unfold fold C3; decide) _ _ _ h.1 (by rw [f, g, e₁]) (by rw [g, k, e₂])
  exact Or.inr ⟨Prod.ext e₁ (Prod.ext e₃ e₅), Prod.ext e₂ (Prod.ext e₄ e₆)⟩

def slice (l : List ℕ) (x : Letter) := ∃ s ∈ sites l, x = letter s

lemma widen {l m : List ℕ} {x} (h : slice l x) (h' : ∀ i ∈ l, i ∈ m) : slice m x := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨s, ?_, rfl⟩
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hs
  refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
  split at hm
  next he => rwa [ite_eq_left (h' _ he)]
  · contradiction

def translate (d : Shift) (x : Letter) : Letter := (x.1, Base.move d x.2)

lemma translate_weak (d : Shift) (x y z : Letter)
    (h : weak (translate d x) (translate d y) (translate d z)) : weak x y z := by
  refine ⟨h.1, fun i => ?_⟩
  exact (show ∀ a b c u, C3 (a + u) (b + u) (c + u) → C3 a b c by
    unfold C3; decide) _ _ _ _ (h.2 i)

lemma move {t w : ℝ} {V : Global cap} {i : Role} (d : Shift)
    (h : Has V (host (grid t)) (slice (Base.labels i 0)) w) :
    Has V (host (grid t)) ((supports t).part i d) w := by
  refine h.embed (translate d) ?_ (fun x y z _ _ _ => translate_weak d x y z) ?_
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hi, hw, e⟩ := listed hs
    have he := congrArg Prod.fst e
    exact ⟨_, hi, _, hw, Prod.ext he rfl⟩
  · intro x _
    change (mass t (translate d x) : ℝ) = (mass t x : ℝ)
    have he : skew (translate d x) = skew x := by simp [skew, translate, Base.move]
    unfold mass first second; rw [he]; rfl

end Shannon.Axial.Basis
