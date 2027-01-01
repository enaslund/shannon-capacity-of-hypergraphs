module

public import Shannon.Region

@[expose] public section

/-!
# Repeating a pair of translated supports

Role 0 denotes the center. Roles 1 to 3 are the first arm with three
different sets of exclusions, and 4 to 6 are the opposite arm. The two
components of a translation act on the first two ternary coordinates.
The supports need not be disjoint.

The two arms use opposite orders on a fresh pair of binary positions
whose weights can be chosen independently.
The center is copied at the all-singleton mask. The finite checks below
prove the first-separation rules and propagate the translation conditions.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target Region
open scoped NNReal

abbrev Trit := Fin 3

abbrev Role := Fin 7
abbrev Shift := Trit × Trit

lemma three_shifts : ∀ a : Shift, a + a + a = 0 := by
  simp only [Prod.forall]
  decide

def left (i : Role) : Bool := i < 4

/-- Forbidden total shifts for a reading through two centers. -/
def banned (i : Role) (d : Shift) : Bool :=
  if i == 0 then d == (1, 1) else
    ((i == 1 || i == 2) && d == (1, 0)) ||
    ((i == 4 || i == 6) && d == (2, 0)) ||
    ((i == 1 || i == 3) && d == (0, 2)) ||
    ((i == 4 || i == 5) && d == (0, 1))

def allow (i j k : Role) (d : Shift) : Bool :=
  if i == 0 && j == 0 then !banned k d
  else if j == 0 && k == 0 then !banned i d
  else if k == 0 && i == 0 then !banned j d
  else if i == 0 then left j == left k || d != 0
  else if j == 0 then left k == left i || d != 0
  else if k == 0 then left i == left j || d != 0
  else true

def host (G : Graph) : Host G.val.Letter :=
  ⟨G.val.H, fun x => G.val.mass x⟩

structure Supports (G : Graph) where
  part : Role → Shift → G.val.Letter → Prop
  test : ∀ {i j k a b c x y z}, part i a x → part j b y → part k c z →
    G.val.H x y z → allow i j k (a + b + c) = true

variable {G : Graph} {V : Global cap}

def Priced (R : Supports G) (V : Global cap) (p : Role → ℝ) :=
  ∀ i a, Has V (host G) (R.part i a) (p i)

namespace Step

abbrev Path := Fin 7

/-- Paths 00, 010, 011, 10, 110, 111, followed by the new center. -/
def mask (i : Role) (x : Path) : Fin 2 × Fin 2 :=
  let m := ![(0, 0), (1, 0), (0, 0), (0, 1), (1, 1), (0, 1), (1, 1)] x
  if left i then m else m.swap

def old (i : Role) : Path → Role :=
  if left i then ![1, 5, 0, 6, if i = 2 then 2 else 1, 0, 0]
  else ![4, 2, 0, 3, if i = 5 then 5 else 4, 0, 0]

def shift (i : Role) : Path → Shift :=
  if left i then ![0, (0, 2), (0, 1), (1, 0), 0, (2, 0), 0]
  else ![0, (2, 0), (1, 0), (0, 1), 0, (0, 2), 0]

def paths (i : Role) : List Path := if i = 0 then [6] else [0, 1, 2, 3, 4, 5]

/-- The first round may restore the extra ordinary tips at path 110 of
role 3. Their incidences with path 111 are paid jointly. -/
def source (extra : Bool) (i : Role) (t : Path) : Role :=
  if extra && i == 3 && t == 4 then 3 else old i t

def possible (extra : Bool) (i j k : Role) (d : Shift) (x y z : Path) : Prop :=
  S2 (mask i x).1 (mask j y).1 (mask k z).1 ∧
  S2 (mask i x).2 (mask j y).2 (mask k z).2 ∧
  allow (source extra i x) (source extra j y) (source extra k z) (d +
    shift i x + shift j y + shift k z) = true

private theorem preserve : ∀ extra i j k d, allow i j k d = false →
    ∀ x ∈ paths i, ∀ y ∈ paths j, ∀ z ∈ paths k, ¬ possible extra i j k d x y z := by
  unfold possible S2
  simp only [Prod.forall]
  decide +kernel

def bitGraph (v u : ℝ) (G : Graph) :=
  Signed.product (Binary.sun v) (Signed.product (Binary.sun u) G)

variable (v u : ℝ) (R : Supports G) (extra : Bool)

def block (i : Role) (a : Shift) (l : List Path) (x : (bitGraph v u G).val.Letter) : Prop :=
  ∃ t ∈ l, (x.1, x.2.1) = mask i t ∧ R.part (source extra i t) (a + shift i t) x.2.2

private lemma read {i j k : Role} {a b c : Shift} {l m n : List Path} {x y z}
    (hx : block v u R extra i a l x) (hy : block v u R extra j b m y)
      (hz : block v u R extra k c n z)
    (h : (bitGraph v u G).val.H x y z) :
    ∃ t ∈ l, ∃ u ∈ m, ∃ w ∈ n, possible extra i j k (a + b + c) t u w := by
  obtain ⟨t, ht, ex, hx⟩ := hx
  obtain ⟨u, hu, ey, hy⟩ := hy
  obtain ⟨w, hw, ez, hz⟩ := hz
  refine ⟨t, ht, u, hu, w, hw, ?_⟩
  unfold possible
  rw [← ex, ← ey, ← ez, show a + b + c + shift i t + shift j u + shift k w =
    a + shift i t + (b + shift j u) + (c + shift k w) by abel]
  exact ⟨h.1, h.2.1, R.test hx hy hz h.2.2⟩

def extend : Supports (bitGraph v u G) where
  part i a := block v u R extra i a (paths i)
  test := by
    intro i j k a b c x y z hx hy hz h
    obtain ⟨t, ht, u, hu, w, hw, he⟩ := read v u R extra hx hy hz h
    by_contra! bad
    exact preserve extra i j k _ (by simpa using bad) t ht u hu w hw he

def Fits (extra : Bool) (s : Bool) (l r : List Path) : Prop :=
  ∀ i : Role, i ≠ 0 → ∀ a b c : Fin 2,
    ∀ x ∈ ![l, r] a, ∀ y ∈ ![l, r] b, ∀ z ∈ ![l, r] c,
      possible extra i i i 0 x y z → split s a b c

private lemma join {s : Bool} {i : Role} {a : Shift} {l r : List Path} {p q : ℝ}
    (hi : i ≠ 0) (hf : Fits extra s l r)
    (A : Has V (host (bitGraph v u G)) (block v u R extra i a l) p)
    (B : Has V (host (bitGraph v u G)) (block v u R extra i a r) q) :
    Has V (host (bitGraph v u G)) (block v u R extra i a (l ++ r)) (gate V s p q) := by
  apply Region.pair A B
  · rintro x ⟨t, ht, h⟩
    exact ⟨t, List.mem_append_left _ ht, h⟩
  · rintro x ⟨t, ht, h⟩
    exact ⟨t, List.mem_append_right _ ht, h⟩
  · have adjust (j : Fin 2) (x) :
        ![block v u R extra i a l, block v u R extra i a r] j x →
          block v u R extra i a (![l, r] j) x := by
      fin_cases j <;> exact id
    intro j k m x y z hx hy hz h
    obtain ⟨t, ht, u, hu, w, hw, he⟩ :=
      read v u R extra (adjust j x hx) (adjust k y hy) (adjust m z hz) h
    rw [three_shifts] at he
    exact hf i hi j k m t ht u hu w hw he

def cost (v u : ℝ) (m : Fin 2 × Fin 2) :=
  (if m.1 = 0 then v else 1) * (if m.2 = 0 then u else 1)

lemma cost_pos (hv : 0 < v) (hu : 0 < u) (m : Fin 2 × Fin 2) : 0 < cost v u m := by
  unfold cost
  split_ifs <;> positivity

lemma pair_mass (hv : 0 < v) (hu : 0 < u) (m : Fin 2 × Fin 2) (x : G.val.Letter) :
    ((bitGraph v u G).val.mass (m.1, m.2, x) : ℝ) = cost v u m * G.val.mass x := by
  change (((Binary.sun v).val.mass _ * ((Binary.sun u).val.mass _ *
    G.val.mass x) : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_mul, NNReal.coe_mul]
  simp only [Binary.sun, Weighted.sun, cost]
  split_ifs <;> simp [Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ hu.le, mul_assoc]

private lemma leaf (hv : 0 < v) (hu : 0 < u) {p}
    (hp : Priced R V p) (i : Role) (a : Shift) (t : Path) :
    Has V (host (bitGraph v u G)) (block v u R extra i a [t])
      (cost v u (mask i t) * p (source extra i t)) := by
  apply (hp (source extra i t) (a + shift i t)).scaled (cost_pos v u hv hu _)
    (fun x => ((mask i t).1, (mask i t).2, x))
  · exact fun _ hx => ⟨t, by simp, rfl, hx⟩
  · exact fun _ _ _ _ _ _ h => h.2.2
  · exact fun x _ => pair_mass v u hv hu (mask i t) x

def arm (V : Global cap) (x y d a b c e : ℝ) :=
  S V (y * S V (x * a) (b + x * d)) (S V (x * c) (e + x * d))

def price (V : Global cap) (v u : ℝ) (p : Role → ℝ) (i : Role) :=
  if i = 0 then p 0 else
    arm V (if left i then v else u) (if left i then u else v) (p 0)
      (p (old i 0)) (p (old i 1)) (p (old i 3)) (p (old i 4))

private lemma factor {x y : ℝ} (hy : 0 ≤ y) (a b d : ℝ) :
    y * S V (x * a) (b + x * d) = S V (y * x * a) (y * b + y * x * d) := by
  rw [S, S, ← ordered.scale V _ hy]
  congr 1
  funext j
  fin_cases j <;> simp <;> ring

private lemma costs (i : Role) (t : Path) :
    let x := if left i then v else u
    let y := if left i then u else v
    cost v u (mask i t) = ![y * x, y, y * x, x, 1, x, 1] t := by
  by_cases h : left i <;> fin_cases t <;> simp [mask, cost, h, mul_comm]

private lemma ordinary (hv : 0 < v) (hu : 0 < u) {p} (hp : Priced R V p)
    (i : Role) (hi : i ≠ 0) (a : Shift) :
    Has V (host (bitGraph v u G)) (block v u R false i a [4, 5])
      (p (old i 4) + (if left i then v else u) * p 0) := by
  have L (t) := leaf v u R false hv hu hp i a t
  simp only [costs, source, Bool.false_and, Bool.false_eq_true, ite_false] at L
  have one := L 4
  change Has _ _ _ (1 * p (old i 4)) at one
  rw [one_mul] at one
  have h := join v u R false (s := false) hi (by unfold Fits possible split S2; decide +kernel)
    one (L 5)
  rw [(show ∀ j, old j 5 = 0 by decide) i] at h
  exact h

def armWith (V : Global cap) (x y d a b c e : ℝ) :=
  S V (y * S V (x * a) (b + x * d)) (S V (x * c) e)

private theorem evaluate (hv : 0 < v) (hu : 0 < u) {p} (hp : Priced R V p)
    {i : Role} (hi : i ≠ 0) (a : Shift) {e : ℝ}
    (he : Has V (host (bitGraph v u G)) (block v u R extra i a [4, 5]) e) :
    Has V (host (bitGraph v u G)) ((extend v u R extra).part i a)
      (armWith V (if left i then v else u) (if left i then u else v) (p 0)
        (p (old i 0)) (p (old i 1)) (p (old i 3)) e) := by
  let x := if left i then v else u
  let y := if left i then u else v
  have hy : 0 < y := by unfold y; split <;> assumption
  have L (t) := leaf v u R extra hv hu hp i a t
  simp only [costs] at L
  have h₁ := join v u R extra (s := false) hi
    ((show ∀ b, Fits b false [1] [2] by unfold Fits possible split S2; decide +kernel) extra)
    (L 1) (L 2)
  have h₃ := join v u R extra (s := true) hi
    ((show ∀ b, Fits b true [0] [1, 2] by unfold Fits possible split S2; decide +kernel) extra)
    (L 0) h₁
  have h₄ := join v u R extra (s := true) hi
    ((show ∀ b, Fits b true [3] [4, 5] by unfold Fits possible split S2; decide +kernel) extra)
    (L 3) he
  have h := join v u R extra (s := true) hi
    ((show ∀ b, Fits b true [0, 1, 2] [3, 4, 5]
      by unfold Fits possible split S2; decide +kernel) extra)
    h₃ h₄
  have eq : source extra i 2 = 0 := (show ∀ j k, source j k 2 = 0 by decide) extra i
  rw [eq] at h h₁
  simp only [source, show ((1 : Path) == 4) = false
    by decide, show ((3 : Path) == 4) = false by decide,
    show ((0 : Path) == 4) = false by decide, Bool.and_false, Bool.false_eq_true, ite_false] at h h₁
  have pos₁ : 0 < y * p (old i 1) + y * x * p 0 := h₁.pos
  have pos₄ : 0 < S V (x * p (old i 3)) e :=
    he.pos.trans_le (ordered.lower V ![_, _] 1)
  rw [armWith, factor hy.le, ordered_value V _ _ pos₄, ordered_value V _ _ pos₁,
    ordered_value V _ _ he.pos]
  simp only [extend, paths, ite_eq_right hi]
  exact h

theorem prices (hv : 0 < v) (hu : 0 < u) {p} (hp : Priced R V p) :
    Priced (extend v u R false) V (price V v u p) := by
  intro i a
  by_cases hi : i = 0
  · subst i
    simpa [price, extend, paths, cost, mask, source, old,
      left] using leaf v u R false hv hu hp 0 a 6
  rw [price, ite_eq_right hi]
  exact evaluate v u R false hv hu hp hi a (ordinary v u R hv hu hp i hi a)

def priceWith (V : Global cap) (v u : ℝ) (p : Role → ℝ) (e : ℝ) (i : Role) :=
  if i = 3 then armWith V v u (p 0) (p 1) (p 5) (p 6) e else price V v u p i

theorem promoted (hv : 0 < v) (hu : 0 < u) {p} (hp : Priced R V p)
    {e : ℝ} (he : ∀ a, Has V (host (bitGraph v u G)) (block v u R true 3 a [4, 5]) e) :
    Priced (extend v u R true) V (priceWith V v u p e) := by
  intro i a
  rw [priceWith]
  split
  next h => subst i; exact evaluate v u R true hv hu hp (by decide : (3 : Role) ≠ 0) a (he a)
  next h =>
    have eq : (extend v u R true).part i a = (extend v u R false).part i a := by
      funext x
      simp [extend, block, source, h]
    rw [eq]
    exact prices v u R hv hu hp i a

end Step
end Shannon.Axial
