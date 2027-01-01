module

public import Shannon.TritLine
public import Shannon.ActiveLayer

@[expose] public section

/-!
# Three affine sections of a ternary product

For each value of the sum of four trits, embed the same fifteen-point
cube inside the corresponding section. Change one of the coordinate
signs for the zero section. This changes which monomials occur in
each of the two children of the ordered comparison. This is the
four-coordinate construction of `2026-12-29-cap-pairs/slice4.md`.
-/

noncomputable section
namespace Shannon.Axial.Wave.Quad
open Tensor Target Region Trit
open scoped NNReal

-- Number the first three coordinates in base three, least significant first.
structure Row where
  w : Fin 3 → ℝ
  pos : ∀ i, 0 < w i

structure Box where
  x : Row
  y : Row
  z : Row

private def row (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Row :=
  ⟨![a, b, c], by intro i; fin_cases i <;> assumption⟩

private lemma row_entry (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i : Fin 3) :
    (row a b b ha hb hb).w i = if i = 0 then a else b := by
  fin_cases i <;> rfl

private def Row.line (r : Row) := ternary.graph r.w ⟨0, r.pos 0⟩

private def Box.grid (B : Box) := Signed.product (Signed.product B.x.line B.y.line) B.z.line

private def pt (i : ℕ) : (Fin 3 × Fin 3) × Fin 3 :=
    ((Fin.ofNat 3 i, Fin.ofNat 3 (i / 3)), Fin.ofNat 3 (i / 9))

private def reads (i j k : ℕ) :=
  C3 (pt i).1.1 (pt j).1.1 (pt k).1.1 ∧ C3 (pt i).1.2 (pt j).1.2 (pt k).1.2 ∧
    C3 (pt i).2 (pt j).2 (pt k).2

private instance (i j k : ℕ) : Decidable (reads i j k) := by
  unfold reads C3
  infer_instance

private def respects {ι : Type} [Fintype ι] (M : Model ι) (l : ι → List ℕ) :=
  ∀ i j k, ∀ x ∈ l i, ∀ y ∈ l j, ∀ z ∈ l k, reads x y z → M.H i j k

private def doubled := [5, 7, 10, 15, 16, 20, 21, 23]
private def first := [13, 17, 25]
private def second := [14, 22, 26]
private def inside := first++second++[0]

variable {T : Graph} (V : Global T)
private abbrev Site := ((Fin 3 × Fin 3) × Fin 3) × Fin 3
private abbrev grid (B : Box) (W : Row) := Signed.product B.grid W.line
private def sum (p : Site) := p.1.1.1 + p.1.1.2 + p.1.2 + p.2
private def signs : Fin 3 → Fin 3 × Fin 3 × Fin 3 := ![(1, 1, 2), (1, 2, 1), (2, 1, 2)]

private def place (s : Fin 3) (i : ℕ) : Site :=
  let x := (signs s).1 * (pt i).1.1
  let y := (signs s).2.1 * (pt i).1.2
  let z := (signs s).2.2 * (pt i).2
  (((x, y), z), s - (x + y + z))

private lemma sum_place (s : Fin 3) (i : ℕ) : sum (place s i) = s := by
  simp [place, sum]

variable (B : Box) (W : Row) (s : Fin 3)

private lemma within {i j k : ℕ}
    (h : (grid B W).val.H (place s i) (place s j) (place s k)) : reads i j k := by
  have nz : ∀ t, (signs t).1 ≠ 0 ∧ (signs t).2.1 ≠ 0 ∧ (signs t).2.2 ≠ 0 := by decide
  have r : ∀ {a : Fin 3}, a ≠ 0 → ∀ {x y z}, C3 (a * x) (a * y) (a * z) → C3 x y z := by
    unfold C3; decide
  exact ⟨r (nz s).1 h.1.1.1, r (nz s).2.1 h.1.1.2, r (nz s).2.2 h.1.2⟩

private def charge (p : Site) :=
  B.x.w p.1.1.1 * B.y.w p.1.1.2 * B.z.w p.1.2 * W.w p.2
private def bill (l : List ℕ) := (l.map fun i => charge B W (place s i)).sum
private def part (l : List ℕ) (p : Site) := ∃ i ∈ l, place s i = p

private lemma leaf (l : List ℕ) (hl : l ≠ [])
    (h : l.Nodup ∧ ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, reads i j k → i = j ∧ j = k) :
    Has V (host (grid B W)) (part s l) (bill B W s l) := by
  have e (p : Site) : charge B W p = ((grid B W).val.mass p : ℝ) := by
    change _ = (((B.x.w p.1.1.1).toNNReal * (B.y.w p.1.1.2).toNNReal *
      (B.z.w p.1.2).toNNReal * (W.w p.2).toNNReal : ℝ≥0) : ℝ)
    simp only [charge, NNReal.coe_mul, Real.coe_toNNReal _ (B.x.pos _).le,
      Real.coe_toNNReal _ (B.y.pos _).le, Real.coe_toNNReal _ (B.z.pos _).le,
      Real.coe_toNNReal _ (W.pos _).le]
  have hp : 0 < bill B W s l := by
    apply List.sum_pos
    · intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact mul_pos (mul_pos (mul_pos (B.x.pos _) (B.y.pos _)) (B.z.pos _)) (W.pos _)
    · simpa using hl
  simp only [bill, e] at hp ⊢
  exact independent (G := grid B W) (f := place s) V h.1 (fun i hi => ⟨i, hi, rfl⟩)
    (fun i hi j hj k hk t => h.2 i hi j hj k hk (within B W s t)) hp

private def sectionPrice := S V (bill B W s doubled)
  (K V (bill B W s first) (bill B W s second) (bill B W s [0]))

private lemma section_has :
    Has V (host (grid B W)) (fun p => sum p = s) (sectionPrice V B W s) := by
  have h : Has V (host (grid B W)) (part s inside)
      (K V (bill B W s first) (bill B W s second) (bill B W s [0])) := by
    refine node (G := grid B W) (P := fun i => part s (![first, second, [0]] i))
      ternary ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact leaf V B W s first (by decide) (by decide +kernel)
      · exact leaf V B W s second (by decide) (by decide +kernel)
      · exact leaf V B W s [0] (by decide) (by decide)
    · rintro i _ ⟨x, hx, rfl⟩
      exact ⟨x, (by decide : ∀ i : Fin 3, ∀ x ∈ ![first, second, [0]] i, x ∈ inside) _ _ hx, rfl⟩
    · have test : respects ternary ![first, second, [0]] := by
        unfold respects ternary C3; decide +kernel
      rintro i j k _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ e
      exact test i j k x hx y hy z hz (within B W s e)
  refine node (G := grid B W) (P := fun i => part s (![doubled, inside] i))
    ordered ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact leaf V B W s doubled (by decide) (by decide +kernel)
    · exact h
  · rintro i _ ⟨x, _, rfl⟩
    exact sum_place s x
  · have test : respects ordered ![doubled, inside] := by
      unfold respects ordered S2; decide +kernel
    rintro i j k _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ e
    exact test i j k x hx y hy z hz (within B W s e)

private lemma project : ternary.price V (sectionPrice V B W) ≤
    ternary.price V B.x.w * ternary.price V B.y.w * ternary.price V B.z.w *
      ternary.price V W.w := by
  rw [ternary.eq V ⟨0, B.x.pos 0⟩, ternary.eq V ⟨0, B.y.pos 0⟩,
    ternary.eq V ⟨0, B.z.pos 0⟩, ternary.eq V ⟨0, W.pos 0⟩]
  change _ ≤ V.val B.x.line * V.val B.y.line * V.val B.z.line * V.val W.line
  rw [← V.multiply _ _ (Signed.product B.x.line B.y.line) rfl,
    ← V.multiply _ _ B.grid rfl, ← V.multiply _ _ (grid B W) rfl]
  have h : Has V (host (grid B W)) (fun _ => True) (ternary.price V (sectionPrice V B W)) := by
    refine node (G := grid B W) (w := sectionPrice V B W) ternary (P :=
      fun s p => sum p = s) (section_has V B W)
      (fun _ _ _ => trivial) ?_
    rintro _ _ _ x y z rfl rfl rfl ⟨⟨⟨a, b⟩, c⟩, d⟩
    have add : ∀ {a b c d e f}, C3 a b c → C3 d e f → C3 (a + d) (b + e) (c + f) := by
      unfold C3
      intro a b c d e f h k
      rw [show a + d + (b + e) + (c + f) = a + b + c + (d + e + f) by ac_rfl, h, k, zero_add]
    exact add (add (add a b) c) d
  exact h.bound _ id (fun _ _ _ _ _ _ e => e) (fun _ _ => rfl)

variable {x y s t u v h l : ℝ}

/-- The section with coordinate sum zero. -/
def zero (x y s t u v h l : ℝ) : ℝ :=
  S V (2 * (x * s * u * h + y * s * u * h + x * (t * u + s * v) * l))
    (K V (x * s * u * (2 * h + l)) (x * s * u * (2 * h + l)) (y * t * v * l))

/-- Either nonzero section, averaging the first two weights of the inner line. -/
def side (x y s t u v h l : ℝ) : ℝ :=
  S V (2 * (x * s * u * h) + (y * s * u + x * (t * u + s * v)) * (h + l))
    (K V (3 / 2 * (x * s * u) * (h + l)) (3 / 2 * (x * s * u) * (h + l)) (y * t * v * h))

/-- The four lines have ordinary weights `x,s,u,h` and exceptional weights `y,t,v,l`. -/
def value (x y s t u v h l : ℝ) :=
  K V (side V x y s t u v h l) (side V x y s t u v h l) (zero V x y s t u v h l)

private lemma rot {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ternary.price V (row b r r hb hr hr).w = K V r r b := (K_rotate V b r r).symm

theorem bound (V : Global cap) (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (hh : 0 < h) (hl : 0 < l) :
    value V x y s t u v h l ≤ K V x x y * K V s s t * K V u u v * K V h h l := by
  let B : Box := ⟨row y x x hy hx hx, row t s s ht hs hs, row v u u hv hu hu⟩
  let W := row l h h hl hh hh
  have H := project V B W
  have e : ∀ i, 0 < sectionPrice V B W i := fun i => (section_has V B W i).pos
  have E : (fun i => sectionPrice V B W i) =
      ![sectionPrice V B W 0, sectionPrice V B W 1, sectionPrice V B W 2] := by
    funext i
    fin_cases i <;> rfl
  rw [show ternary.price V (sectionPrice V B W) =
    K V (sectionPrice V B W 0) (sectionPrice V B W 1) (sectionPrice V B W 2) from
    congrArg (ternary.price V) E, ← K_rotate V] at H
  have he : sectionPrice V B W 2 = sectionPrice V B W 1 := by
    simp only [sectionPrice, bill, doubled, first, second,
      List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rfl
  rw [he] at H
  have h0 : sectionPrice V B W 0 = zero V x y s t u v h l := by
    simp (config := { decide := true }) only [sectionPrice, bill, doubled, first, second,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, charge,
      B, W, row_entry, ite_true, ite_false]
    unfold zero
    congr 1
    · ring
    congr 1 <;> ring
  have h1 : side V x y s t u v h l ≤ sectionPrice V B W 1 := by
    simp (config := { decide := true }) only [sectionPrice, bill, doubled, first, second,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, charge,
      B, W, row_entry, ite_true, ite_false]
    unfold side
    apply ordered.mono V
    · intro i
      fin_cases i
      · dsimp; positivity
      · exact (Trit.pos V (by positivity) _ _).le
    intro i
    fin_cases i
    · exact le_of_eq (by dsimp; ring)
    dsimp
    apply le_trans _ (K_balance V (by positivity) (by positivity) (by positivity))
    exact le_of_eq (by congr 1 <;> ring)
  have hr : K V (side V x y s t u v h l) (side V x y s t u v h l) (zero V x y s t u v h l) ≤
      K V (sectionPrice V B W 1) (sectionPrice V B W 1) (sectionPrice V B W 0) :=
    Trit.mono V (e 1).le (e 1).le (e 0).le h1 h1 h0.ge
  exact (hr.trans H).trans_eq (by simp only [B, W, rot])

end Shannon.Axial.Wave.Quad
