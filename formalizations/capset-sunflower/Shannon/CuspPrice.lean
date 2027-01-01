module

public import Shannon.CuspArms

@[expose] public section

/-!
# Pricing the two asymmetric arms

Each group has a mask on the two new bits and a translation of its
old words. When testing a triple we can redistribute its translations
among the three words as long as their sum is unchanged.
-/

noncomputable section
namespace Shannon.Axial.Cusp
open Tensor Target Region
open Words (bit)
open scoped NNReal

abbrev Letter := Fin 2 × Fin 2 × Base.Letter

def placed (g : ℕ) (s : Shift) (x : Base.Letter) : Letter :=
  ((masks g).1, (masks g).2, x.1, Base.move (vector s) x.2)

def site (g : ℕ) (s : Shift) (x : Letter) :=
  ∃ y, table.slice (source g) y ∧ x = placed g s y

def part (l : List ℕ) (a : Shift) (x : Letter) :=
  ∃ g ∈ l, g ∈ groups ∧ site g (a + shift g) x

def graph (x y v : ℝ) := Step.bitGraph x y (Base.graph v)

variable {x y v : ℝ} {r s t : ℕ} {a b c : Shift} {u w z : Letter}

private lemma test_outside (hr : test r s t = true)
    (h : reads (r / 2) (s / 2) (t / 2) = true) :
    outside (r / 2) (s / 2) (t / 2) = true := by
  simpa only [test, h, Bool.not_true, Bool.false_or] using hr

private lemma digit_eq {g i w} (hg : g ∈ groups) (hi : i ∈ source g) (hw : table.Listed i w) :
    Base.point (move g w) = Base.move (vector (shift g)) (Base.point w) := by
  obtain ⟨l, hl, hw⟩ := hw
  exact funext (translated g hg (i, l) hl hi w hw)

private theorem read (hr : r ∈ groups) (hs : s ∈ groups) (ht : t ∈ groups)
    (hu : site r a u) (hw : site s b w) (hz : site t c z)
    (e : shift r + shift s + shift t = a + b + c) (h : (graph x y v).val.H u w z) :
    outside r s t = true := by
  obtain ⟨_, ⟨i, hi, d, hd, rfl⟩, rfl⟩ := hu
  obtain ⟨_, ⟨j, hj, f, hf, rfl⟩, rfl⟩ := hw
  obtain ⟨_, ⟨k, hk, g, hg, rfl⟩, rfl⟩ := hz
  have add (p q : Shift) : vector (p + q) = vector p + vector q := by
    simp [vector, Prod.mk_add_mk, add_comm]
  have eq := congrArg vector e
  simp only [add] at eq
  have bit' (r i : ℕ) : bit (2 * r + i % 2) = bit i := by simp [bit, Nat.add_mod]
  have idx (r i : ℕ) : (2 * r + i % 2) / 2 = r := by omega
  have m : reads r s t = true := decide_eq_true ⟨h.1, h.2.1⟩
  have p := layout.checked (listed hr hi hd) (listed hs hj hf) (listed ht hk hg)
    (by rw [bit', bit', bit']; exact h.2.2.1) (by
      rw [digit_eq hr hi hd, digit_eq hs hj hf, digit_eq ht hk hg]
      exact Base.relocate h.2.2.2 eq)
  rcases p with p | ⟨h₁, h₂, _⟩
  · simpa only [idx] using test_outside p (by simpa only [idx] using m)
  · have a : r = s := by omega
    have b : s = t := by omega
    subst s t
    revert hr
    exact (by decide : ∀ r ∈ groups, outside r r r = true) r

private lemma adjust {i : Role} {d : Fin 6} (hr : r ∈ paths i)
    (hd : i = 0 ∨ d = 0) (h : site r a u) :
    r + d.val ∈ groups ∧ site (r + d.val) a u ∧ shift (r + d.val) = shift r + shift d.val := by
  obtain ⟨hg, he, hm, hs⟩ := transfer r (paths_mem i r hr) d (hd.imp_left (by
    rintro rfl; simpa [paths] using hr))
  exact ⟨hg, by simpa only [site, placed, he, hm] using h, hs⟩

def supports (x y v : ℝ) : Supports (graph x y v) where
  part i := part (paths i)
  test := by
    rintro i j k a b c u w z ⟨r, hr, _, hu⟩ ⟨s, hs, _, hw⟩ ⟨t, ht, _, hz⟩ h
    by_contra! bad
    obtain ⟨d, e, f, hd, he, hf, eq, no⟩ := exclusions i j k _ (by simpa using bad)
    obtain ⟨hr', hu', r'⟩ := adjust hr hd hu
    obtain ⟨hs', hw', s'⟩ := adjust hs he hw
    obtain ⟨ht', hz', t'⟩ := adjust ht hf hz
    have y := read hr' hs' ht' hu' hw' hz' (by
      rw [r', s', t']
      calc
        _ = shift r + shift s + shift t + (a + b + c) := by rw [← eq]; abel
        _ = _ := by abel) h
    rw [no r hr s hs t ht] at y
    contradiction


abbrev On (V : Global cap) (x y v : ℝ) (a : Shift) (l : List ℕ) :=
  Has V (host (graph x y v)) (part l a)

variable {V : Global cap} {l m : List ℕ} {p q : ℝ}

theorem join (ord : Bool) (A : On V x y v a l p) (B : On V x y v a m q)
    (h : ∀ i j k : Fin 2, ∀ r ∈ ![l, m] i, ∀ s ∈ ![l, m] j, ∀ t ∈ ![l, m] k,
        outside r s t = true → split ord i j k := by unfold split S2; decide +kernel) :
    On V x y v a (l ++ m) (if ord then S V p q else p + q) := by
  have e : (if ord then S V p q else p + q) = gate V ord p q := by
    cases ord
    · rfl
    · exact ordered_value V p q B.pos
  rw [e]
  apply Region.pair A B
  · rintro _ ⟨r, hr, hu⟩
    exact ⟨r, List.mem_append_left _ hr, hu⟩
  · rintro _ ⟨r, hr, hu⟩
    exact ⟨r, List.mem_append_right _ hr, hu⟩
  · have pick (i : Fin 2) (u) : ![part l a, part m a] i u → part (![l, m] i) a u := by
      fin_cases i <;> exact id
    intro i j k u w z hu hw hz e
    obtain ⟨r, hr, hr', hu⟩ := pick i u hu
    obtain ⟨s, hs, hs', hw⟩ := pick j w hw
    obtain ⟨t, ht, ht', hz⟩ := pick k z hz
    apply h i j k r hr s hs t ht
    refine read hr' hs' ht' hu hw hz ?_ (x := x) (y := y) (v := v) e
    calc
      _ = shift r + shift s + shift t + (a + a + a) := by
        rw [three_shifts, add_zero]
      _ = _ := by abel

theorem leaf (V : Global cap) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (a : Shift) (g : ℕ) (hg : g ∈ groups := by decide) :
    On V x y v a [g] (Step.cost x y (masks g) * price V v g) := by
  apply (section_price V hv g hg).scaled (Step.cost_pos x y hx hy _) (placed g (a + shift g))
  · exact fun _ hu => ⟨g, by simp, hg, _, hu, rfl⟩
  · intro u w z _ _ _ h
    exact ⟨h.2.2.1, Base.unmove (vector (a + shift g)) (x := u.2) (y := w.2) (z := z.2)
      h.2.2.2⟩
  · intro u _
    exact Step.pair_mass (G := Base.graph v) x y hx hy (masks g)
      (u.1, Base.move (vector (a + shift g)) u.2)

end Shannon.Axial.Cusp

/-!
## The eleven-center initial prices

The two arms reverse the order of the first pair of binary coordinates.
Path 011 contributes ten translates and path 1011 contributes twelve.
The last summand is the single translate on path 11.
-/

namespace Shannon.Axial.Cusp
open Tensor Target Region

variable (V : Global cap)

def arm (x y p q : ℝ) :=
  S V (S V (x * y * p) (y * q + x * y * 10)) (S V (x * q) (p + x * 12) + y)

def prices (x y v : ℝ) : Role → ℝ :=
  let r := arm V x y (p V v) (q V v)
  let s := arm V y x (q V v) (p V v)
  ![11, r, r, r, s, s, s]

private lemma prices_ok {x y v : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) :
    Priced (supports x y v) V (prices V x y v) := by
  intro i a
  have L := @leaf _ _ _ V hx hy hv a
  have c := L 0
  have w := join true
    (join true (L 8) (join false (L 9) (L 10)))
    (join false (join true (L 11) (join false (L 12) (L 13)))
      (L 14))
  have e := join true
    (join true (L 16) (join false (L 17) (L 18)))
    (join false (join true (L 19) (join false (L 20) (L 21)))
      (L 22))
  norm_num [Step.cost, masks, price] at c w e
  rw [mul_comm x y] at e
  fin_cases i <;> first | exact c | exact w | exact e

theorem start (t x y : Contact V) :
    Fit V (capacity C3 ^ 6 / t.y / (x.y * y.y)) (prices V x.v y.v t.v) :=
  ⟨_, _, prices_ok V x.vp y.vp t.vp, Step.bill x y (Base.cost V t)⟩

end Shannon.Axial.Cusp
