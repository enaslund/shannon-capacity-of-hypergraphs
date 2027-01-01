module

public import Shannon.FlowerGeomCube
public import Shannon.FlowerBudget

@[expose] public section

/-!
# Restrictions on four and six positions

The first has the four-role shell quotient. In the second we distinguish
the first bit, then the second, leaving a seven-word graph on four bits.
All five prices refer to the actual induced graphs, so the same prices
may be used in other decompositions of a larger product.
-/

noncomputable section
namespace Shannon.Flower.Mask
open Tensor Target Cube
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def first : List ℕ := [1, 2, 4, 8, 16, 32]
def last := Cube.triples.map (63 ^^^ ·)
def odd := first ++ [63] ++ Cube.triples ++ last

def fiveOdd := Tree.signed (.row [2, 4, 8, 16, 32])
  (.row [52, 42, 38, 28, 26]) (.row [56, 50, 44, 22, 14])

/-- Odd masks on positions 2–5, each with a common bit at 1. -/
def side : List ℕ := [58, 54, 46, 30, 6, 10, 18, 34]

def four : List ℕ := [12, 20, 24, 36, 40, 48, 60]
def five := side ++ four
def even := fiveOdd.masks.map (· ||| 1) ++ five

variable {T : Graph} (V : Global T)

def P := V.val (block odd (by decide))
def Q := V.val (block even (by decide))
def B := V.val (block five (by decide))
def G := V.val (block side (by decide))
def W := V.val (block four (by decide))

lemma p_odd : shellCost V 6 1 10 ≤ P V := by
  have a := row V (fun i => show 0 < unit i from one_pos) (l := first) (by decide +kernel)
  have b := single V (w := unit) (x := 63) one_pos
  have c := row V (fun i => show 0 < unit i from one_pos) (l := Cube.triples) (by decide +kernel)
  have d := row V (fun i => show 0 < unit i from one_pos) (l := last) (by decide +kernel)
  have e := (a.shell b c d (by decide +kernel)).bound (by decide)
  have h : (first.map unit).sum = 6 := by norm_num [first, unit]
  have k : (Cube.triples.map unit).sum = 10 := by norm_num [Cube.triples, unit]
  have l : (last.map unit).sum = 10 := by norm_num [last, Cube.triples, unit]
  rw [h, k, l] at e
  exact e

lemma five_odd : Pay V unit fiveOdd.masks (5 * A V 1 1 1) := by
  have h := fiveOdd.sound V (fun i => show 0 < unit i from one_pos) (by decide +kernel)
  rw [← A_mul V (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num [fiveOdd, Tree.eval, unit] at h ⊢
  exact h

lemma p_even : S V (5 * A V 1 1 1) (B V) ≤ Q V := by
  have a := (five_odd V).lift (u := unit) 62 1 one_pos (by decide +kernel) (by simp [unit])
  rw [one_mul] at a
  exact (a.ord (whole V (b := five) (by decide)) (by decide +kernel)).bound (by decide)

lemma p_five : S V (G V) (W V) ≤ B V := by
  have a := whole V (b := side) (by decide)
  exact (a.ord (whole V (b := four) (by decide)) (by decide +kernel)).bound (by decide)

end Shannon.Flower.Mask

/-!
## Three nonempty tag masks

Each of the three masks 192, 64 and 128 is a letter of a restriction
of the binary square. Its price can be bounded directly or by first
paying for an additional four-corner tag. The latter calculation uses
nine cells of the twelve-letter product.
-/

namespace Shannon.Flower.Mask

open Tensor Target

def beam : List ℕ := [192, 64, 128]

namespace Corner
open Region Trees
open Trees.Tree (leaf pair)

def label : Fin 3 → ℕ := ![192, 64, 128]
def shape : Model (Fin 3) :=
  ⟨fun i j k => Reads (label i) (label j) (label k), fun _ => ⟨rfl, rfl⟩⟩

instance shapeH (i j k) : Decidable (shape.H i j k) := by
  unfold shape
  infer_instance

private def slot (n : ℕ) := (Fin.ofNat 3 (n / 4), Fin.ofNat 4 n)
private def pt (i j : ℕ) := leaf (4 * i + j)
private def plus := pair false 0
private def sun := pair true 0

private def plan :=
  sun (sun (pt 0 3) (pt 2 3)) (sun
    (sun (plus (pt 0 1) (pt 1 2)) (plus (pt 1 1) (sun (pt 0 0) (pt 2 0))))
    (plus (pt 1 0) (pt 2 1)))

variable {T : Graph} (V : Global T) {t w a b c d : ℝ}

private lemma estimate (ht : 0 < t) (hw : 0 < w) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : Corners.K V a b c d = 1) :
    Wide.cornerTag V t w a b c d ≤ shape.price V ![t * w, t, w] := by
  have p : Nonneg ![t * w, t, w] := by intro i; fin_cases i <;> simp <;> positivity
  have q : Nonneg ![a, b, c, d] := by intro i; fin_cases i <;> simp <;> positivity
  have x := (Trees.Budget.model V shape p).pair (Trees.Budget.model V Corners.evenModel q)
  have z := x.tree slot (R := together shape.H Corners.evenRel) (fun _ _ _ e => e)
    (t := plan) (by decide +kernel)
  have e {r : ℝ} (hr : 0 < r) : S V (t * w * r) (w * r) = w * r * S V t 1 := by
    rw [← S_mul V (mul_pos hw hr).le]
    ring_nf
  simp only [plan, sun, plus, pt, Trees.Tree.run, exactPrices, ↓reduceIte] at z
  norm_num [cross, ground, slot, Fin.ofNat] at z
  change _ ≤ _ * Corners.K V a b c d at z
  rw [h, mul_one, e hd, e ha] at z
  exact z

lemma price (ht : 0 < t) (hw : 0 < w) :
    Pay V (tagged t w 1) beam (shape.price V ![t * w, t, w]) := by
  refine node shape ![[192], [64], [128]] _ ?_ ?_ (by unfold shape; decide +kernel)
  · intro i
    fin_cases i
    · exact Region.point (x := 192) (by simp) (mul_pos ht hw) (by simp +decide [host, tagged])
    · exact Region.point (x := 64) (by simp) ht (by simp +decide [host, tagged])
    · exact Region.point (x := 128) (by simp) hw (by simp +decide [host, tagged])
  · decide

theorem beam_tagged (ht : 0 < t) (hw : 0 < w) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : Corners.K V a b c d = 1) :
    Pay V (tagged t w 1) beam (Wide.cornerTag V t w a b c d) := by
  refine (price V ht hw).lower ?_ (estimate V ht hw ha hb hc hd h)
  exact (mul_pos (mul_pos hw hd)
    (show 0 < S V t 1 from one_pos.trans_le (ordered.lower V ![t, 1] 1))).trans_le
      (ordered.lower V ![_, _] 0)

end Corner
end Shannon.Flower.Mask

/-!
## The common part of two three-tag comparisons

The third tag already has price one and weights `(u,z)`. The other
tags have weights `(t,1)` and `(w,1)`. All four cycle edges receive
copies of the same estimate for the three nonempty tag masks.
-/

namespace Shannon.Flower.Mask.Pairs
open Tensor Target
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def lanes (t w u z : ℝ) (x : ℕ) := tagged t w 1 x * if x.testBit 8 then u else z

def both (x : ℕ) := [x + 256, x]
def level (x : ℕ) := beam.map (· ||| x)
def copies (x : ℕ) := level (x + 256) ++ level x

def high := copies 12 ++ copies 48 ++ copies 36 ++ copies 24
def bottom := (both 212 ++ [488]) ++ (both 148 ++ both 60 ++ [360]) ++ (both 84 ++ [424, 296])

variable {T : Graph} {V : Global T} {t w u z r a : ℝ} {l : List ℕ}

lemma budget (ht : 0 < t) (hw : 0 < w) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) (h : Pay V (lanes t w u z) l a)
    (hl : ∀ x ∈ l, x < 2 ^ 9 ∧ x % 2 ^ 6 ∈ four) :
    a ≤ W V * S V t 1 * S V w 1 := by
  have e : Pay V (tagged t w (u / z)) l (z⁻¹ * a) := by
    refine Region.Has.scaled h (inv_pos.mpr hz) id (fun _ e => e)
      (fun _ _ _ _ _ _ => id) ?_
    intro x _
    change tagged t w (u / z) x = z⁻¹ * lanes t w u z x
    unfold lanes tagged
    split_ifs <;> field_simp
  have p := e.product (b := four) (by decide) 6 9 (tags t w (u / z))
    (pos_tags ht hw (div_pos hu hz)) hl (by
      intro x _
      rw [digit_succ (n := 8) (by decide), digit_succ (n := 7) (by decide),
        digit_succ (n := 6) (by decide)]
      simp [tagged, tags, digits])
  have eq : S V (u / z) 1 = z⁻¹ :=
    eq_inv_of_mul_eq_one_right ((S_scale V u z hu.le hz).symm.trans hs)
  rw [cost_succ V (n := 8) (by decide), cost_succ V (n := 7) (by decide),
    cost_succ V (n := 6) (by decide), show cost V (tags t w (u / z)) 6 6 = 1 from by simp [cost],
    one_mul, show tags t w (u / z) 6 = t from rfl, show tags t w (u / z) 7 = w from rfl,
    show tags t w (u / z) 8 = u / z from rfl, eq] at p
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hz)).mp
    (p.trans_eq (by unfold W; ring))

lemma point (V : Global T) {x : ℕ} (ha : 0 < a) (he : lanes t w u z x = a) :
    Pay V (lanes t w u z) [x] a := Region.point (x := x) (by simp) ha he

lemma together {x : ℕ} (hu : 0 < u) (hz : 0 < z) (hs : S V u z = 1)
    (ha : 0 < a) (he : lanes t w u z (x + 256) = a * u)
    (hf : lanes t w u z x = a * z) : Pay V (lanes t w u z) (both x) a := by
  have e : Avoid [x + 256] [x] := by
    simp only [Avoid, List.mem_singleton, forall_eq]
    intro h
    have hx : x + 256 ≤ x := by simpa using (Nat.left_le_or.trans_eq h.1)
    omega
  have q := (point V (mul_pos ha hu) he).ord (point V (mul_pos ha hz) hf) e
  rw [S_mul V ha.le, hs, mul_one] at q
  exact q

lemma lift (x : ℕ) (h : Pay V (tagged t w 1) beam r) (ha : 0 < a)
    (e : ∀ y ∈ beam, (y ||| x) &&& 192 = y)
    (f : ∀ y ∈ beam, lanes t w u z (y ||| x) = a * tagged t w 1 y) :
    Pay V (lanes t w u z) (level x) (a * r) := h.lift 192 x ha e f

private lemma copy (x : ℕ) (hx : x ∈ [12, 48, 36, 24]) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) (h : Pay V (tagged t w 1) beam r) :
    Pay V (lanes t w u z) (copies x) r := by
  have g : Pay V (lanes t w u z) (level (x + 256)) (u * r) := by
    apply lift _ h hu
    · exact (by decide : ∀ x ∈ [12, 48, 36, 24], ∀ y ∈ beam, (y ||| (x + 256)) &&& 192 = y) x hx
    · simp only [beam, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl <;> rintro _ (rfl|rfl|rfl) <;>
        simp +decide [lanes, tagged] <;> ring
  have j : Pay V (lanes t w u z) (level x) (z * r) := by
    apply lift _ h hz
    · exact (by decide : ∀ x ∈ [12, 48, 36, 24], ∀ y ∈ beam, (y ||| x) &&& 192 = y) x hx
    · simp only [beam, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl <;> rintro _ (rfl|rfl|rfl) <;>
        simp +decide [lanes, tagged] <;> ring
  have e : Avoid (level (x + 256)) (level x) := by
    exact (by decide +kernel : ∀ y ∈ [12, 48, 36, 24], Avoid (level (y + 256)) (level y)) x hx
  have p := g.ord j e
  rw [mul_comm u, mul_comm z, S_mul V h.pos.le, hs, mul_one] at p
  exact p

lemma cycle (hu : 0 < u) (hz : 0 < z) (hs : S V u z = 1)
    (h : Pay V (tagged t w 1) beam r) :
    Pay V (lanes t w u z) high (4 * r) := by
  have p := (copy 12 (by decide) hu hz hs h).sum (copy 48 (by decide) hu hz hs h)
    (by decide +kernel)
  have q := p.sum (copy 36 (by decide) hu hz hs h) (by decide +kernel)
  have v := q.sum (copy 24 (by decide) hu hz hs h) (by decide +kernel)
  rwa [show 4 * r = r + r + r + r by ring]

end Shannon.Flower.Mask.Pairs

/-!
## A four-position even block with two tags

Edges 20 and 40 form a matching. We defer the two untagged entries
and attach them to cycle edges 48 and 36 in the two middle steps of
the final ordered chain.
-/

namespace Shannon.Flower.Mask.Pairs
open Tensor Target
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

variable {T : Graph} {V : Global T} {t w u z r : ℝ}

private lemma full (t w : ℝ) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) (x : ℕ) (hx : x ∈ [12, 20, 24, 36, 48, 60]) :
    Pay V (lanes t w u z) (both x) 1 := by
  apply together hu hz hs one_pos
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [lanes, tagged]

private lemma matching (ht : 0 < t) (hw : 0 < w) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) : Pay V (lanes t w u z) bottom (Wide.bridge V t w u) := by
  have i := together (t := t) (w := w) (x := 212) hu hz hs (mul_pos ht hw)
    (by simp +decide [lanes, tagged]) (by simp +decide [lanes, tagged])
  have j := together (t := t) (w := w) (x := 148) hu hz hs hw
    (by simp +decide [lanes, tagged]) (by simp +decide [lanes, tagged])
  have k := together (t := t) (w := w) (x := 84) hu hz hs ht
    (by simp +decide [lanes, tagged]) (by simp +decide [lanes, tagged])
  have x := i.sum (point V (x := 488) (mul_pos (mul_pos ht hw) hu)
    (by simp +decide [lanes, tagged])) (by decide +kernel)
  have y := (j.sum (full t w hu hz hs 60 (by decide)) (by decide +kernel)).sum
    (point V (x := 360) (mul_pos ht hu) (by simp +decide [lanes, tagged])) (by decide +kernel)
  have z' := k.sum ((point V (x := 424) (mul_pos hw hu)
    (by simp +decide [lanes, tagged])).ord
    (point V (x := 296) hu (by simp +decide [lanes, tagged])) (by decide)) (by decide +kernel)
  have p := (x.ord y (by decide +kernel)).ord z' (by decide +kernel)
  have e : S V (w * u) u = u * S V w 1 := by rw [← S_mul V hu.le, mul_one, mul_comm]
  rw [e, show t * w + t * w * u = t * w * (1 + u) by ring] at p
  exact p

private lemma low (hz : 0 < z) (u : ℝ) (h : Pay V (tagged t w 1) beam r) :
    Pay V (lanes t w u z) (level 40) (z * r) := by
  apply lift _ h hz (by decide)
  simp only [beam, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl|rfl|rfl) <;> simp +decide [lanes, tagged] <;> ring

def extended (V : Global T) (t w u z r : ℝ) :=
  let p := S V (4 * r) (S V (Wide.bridge V t w u) (u + z * r))
  S V (S V (S V (S V p 1) (1 + z)) (1 + z)) 1

theorem extended_le (ht : 0 < t) (hw : 0 < w) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) (h : Pay V (tagged t w 1) beam r) :
    extended V t w u z r ≤ W V * S V t 1 * S V w 1 := by
  have x := (point V (x := 276) hu (by simp +decide [lanes, tagged])).sum
    (low hz u h) (by decide +kernel)
  have p := (matching ht hw hu hz hs).ord x (by decide +kernel)
  have q := (cycle hu hz hs h).ord p (by decide +kernel)
  have s := (full t w hu hz hs 48 (by decide)).sum
    (point V (x := 20) hz (by simp +decide [lanes, tagged])) (by decide +kernel)
  have r := (full t w hu hz hs 36 (by decide)).sum
    (point V (x := 40) hz (by simp +decide [lanes, tagged])) (by decide +kernel)
  have v := q.ord (full t w hu hz hs 24 (by decide)) (by decide +kernel)
  have g := (v.ord s (by decide +kernel)).ord r (by decide +kernel)
  have e := g.ord (full t w hu hz hs 12 (by decide)) (by decide +kernel)
  exact budget ht hw hu hz hs e (by decide +kernel)

end Shannon.Flower.Mask.Pairs
