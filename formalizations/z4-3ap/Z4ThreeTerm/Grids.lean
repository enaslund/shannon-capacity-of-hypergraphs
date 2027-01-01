module

public import Z4ThreeTerm.Graphs

/-!
# Recursion with one pending block

An initial set of parities is followed by several extra labels. We
can pair a pending block with a new block, recurse on a smaller set of
grid entries, or append an extra label. `Panel.recurse` proves the
resulting pair of inequalities.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec
open Finset

/-! ## Stacked blocks and a two-state recurrence -/

section
open Filter

variable {A B X : Board} {m n : ℕ} {u v : ℝ}

theorem grid_assoc (A B X : Board) : Grid (Grid A B) X = Grid A (Grid B X) := by
  simp only [Grid, Nat.add_assoc, pow_add, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, and_assoc]

theorem Pays.flip (a : Pays (Grid (Grid A X) B) u) : Pays (Grid X (Grid A B)) u := by
  rw [← grid_assoc]
  obtain ⟨c, hc, g⟩ := a
  refine ⟨c, hc, fun n => ?_⟩
  obtain ⟨C, hC⟩ := g n
  let d := (Grid A X).dim
  let e := (Grid X A).dim
  let first (x : Letter) := lo A.dim (lo d x)
  let second (x : Letter) := hi A.dim (lo d x)
  let f (x : Letter) := combine e (combine X.dim (second x) (first x)) (hi d x)
  have hf (x : Letter) (h : (Grid (Grid A X) B).valid x) :
      (Grid (Grid X A) B).valid (f x) ∧ lo X.dim (lo e (f x)) = second x ∧
      hi X.dim (lo e (f x)) = first x ∧ hi e (f x) = hi d x := by
    obtain ⟨a, b⟩ := valid_split h
    obtain ⟨p, q⟩ := valid_split a
    obtain ⟨r, s, t⟩ := valid_combine q p
    obtain ⟨k, l, m⟩ := valid_combine r b
    exact ⟨k, (congrArg (lo X.dim) l).trans s, (congrArg (hi X.dim) l).trans t, m⟩
  let D : Family (Grid (Grid X A) B) (Fin n) :=
    { Key := C.Key
      word x j := f (C.word x j)
      inside x j := (hf _ (C.inside x j)).1
      sep := by
        intro x y z h
        apply C.sep x y z
        intro j
        have h' := (hf _ (C.inside x j)).2
        have h'' := (hf _ (C.inside y j)).2
        have h''' := (hf _ (C.inside z j)).2
        obtain ⟨p, q⟩ := hits_split e (h j)
        obtain ⟨r, s⟩ := hits_split X.dim p
        apply hits_join d
        · apply hits_join A.dim
          · simpa only [h'.2.1, h''.2.1, h'''.2.1] using s
          · simpa only [h'.1, h''.1, h'''.1] using r
        · simpa only [h'.2.2, h''.2.2, h'''.2.2] using q }
  exact ⟨D, hC⟩

/-- Additional copies made available to one of two simultaneous inequalities. -/
def stack (A : Board) : ℕ → Board
  | 0 => Cube 0
  | n + 1 => Grid A (stack A n)

theorem stack_zero (ha : A.valid (0, 0)) (n : ℕ) : (stack A n).valid (0, 0) := by
  induction n with
  | zero => simp [stack, Board.valid, Cube]
  | succ n ih => simpa [stack, combine] using (valid_combine ha ih).1

def unstack (A : Board) : (n : ℕ) → Letter → Fin n → Letter
  | 0, _, j => Fin.elim0 j
  | n + 1, x, j => Fin.cases (lo A.dim x) (unstack A n (hi A.dim x)) j

theorem unstack_valid {x : Letter} (h : (stack A n).valid x) (j : Fin n) :
    A.valid (unstack A n x j) := by
  induction n generalizing x with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [stack] at h
    obtain ⟨h1, h2⟩ := valid_split h
    cases j using Fin.cases with
    | zero => simpa [unstack] using h1
    | succ j => simpa [unstack] using ih h2 j

theorem unstack_hits {x y z : Letter} (hx : (stack A n).valid x)
    (hy : (stack A n).valid y) (hz : (stack A n).valid z)
    (h : ∀ j, Hits (unstack A n x j) (unstack A n y j) (unstack A n z j)) :
    Hits x y z := by
  induction n generalizing x y z with
  | zero =>
    simp only [stack, Cube, Board.valid, pow_zero, Nat.lt_one_iff] at hx hy hz
    simp [Hits, hx.1, hx.2.1, hy.1, hz.1, hz.2.1]
  | succ n ih =>
    rw [stack] at hx hy hz
    apply hits_join A.dim
    · simpa [unstack] using h 0
    · exact ih (valid_split hx).2 (valid_split hy).2 (valid_split hz).2
        (fun j => by simpa [unstack] using h j.succ)

theorem Pays.unroll (ha : A.valid (0, 0)) (hn : 0 < n)
    (hu : 1 ≤ u) (a : Pays (stack A n) (u ^ n)) : Pays A u := by
  obtain ⟨c, hc, g⟩ := a
  apply Pays.divide ha hn hu hc
  intro m
  obtain ⟨C, h⟩ := g m
  let D : Family A (Fin m × Fin n) :=
    { Key := C.Key
      word x j := unstack A n (C.word x j.1) j.2
      inside x j := unstack_valid (C.inside x j.1) j.2
      sep x y z h := C.sep x y z (fun j => unstack_hits (C.inside x j)
        (C.inside y j) (C.inside z j) (fun k => h (j, k))) }
  exact ⟨D.perm finProdFinEquiv.symm, h⟩

/-- A two-state recurrence. Its second state includes a pending X block.
The estimates for the inputs share the same scale factor. -/
theorem two_state {p t : ℝ} (ha : A.valid (0, 0)) (hx : X.valid (0, 0))
    (hp : 1 ≤ p) (ht : p ≤ t) (hu : 1 ≤ u) (hu' : u < t)
    (step : ∀ B : Board, B.valid (0, 0) → ∀ s : ℝ, 0 < s → 1 ≤ s * p →
      Pays B s → Pays (Grid X B) (s * p) →
      Pays (Grid A B) (s * t) ∧ Pays (Grid X (Grid A B)) (s * t * p)) :
    Pays A u := by
  have hp' := zero_lt_one.trans_le hp
  have ht' := hp.trans ht
  have r (n : ℕ) : Pays (stack A n) (t ^ n / p) ∧
      Pays (Grid X (stack A n)) (t ^ n / p * p) := by
    induction n with
    | zero =>
      rw [pow_zero, div_mul_cancel₀ _ hp'.ne']
      have e := stack_zero ha 0
      exact ⟨(Pays.one e).mono (by positivity) ((div_le_one hp').mpr hp),
        Pays.one (by simpa [combine] using (valid_combine hx e).1)⟩
    | succ n ih =>
      have e : 1 ≤ t ^ n / p * p := by rw [div_mul_cancel₀ _ hp'.ne']; exact one_le_pow₀ ht'
      rw [pow_succ, mul_div_right_comm, stack]
      exact step _ (stack_zero ha n) _ (by positivity) e ih.1 ih.2
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (absorb (zero_lt_one.trans_le hu) hu' hp' 0)).exists
  apply Pays.unroll ha hn hu
  apply (r n).1.mono (by positivity)
  rw [le_div_iff₀ hp', mul_comm]
  simpa using h.le

end

/-! ## Attaching an independent block to one class -/

section
variable {A B : Board} {tag tag' : ℕ → ℕ} {i l n : ℕ} {k : Kind} {u v : ℝ}

/-- A change of labels preserving strict moves out of the class. -/
theorem Offers.relabel (a : Offers A tag k i u)
    (eq : ∀ p, tag p = i → tag' p = l) (lt : ∀ p, i < tag p → l < tag' p) :
    Offers A tag' k l u := by
  obtain ⟨c, hc, g⟩ := a
  refine ⟨c, hc, fun n => ?_⟩
  obtain ⟨T, h⟩ := g n
  let D : Tile A tag' k l n :=
    { Key := T.Key
      sym := T.sym
      inside x j a r := ⟨(T.inside x j a r).1, eq _ (T.inside x j a r).2⟩
      move := by
        intro x z j a b y ha hb hy hit
        obtain ⟨h1, h2⟩ := T.move x z j a b y ha hb hy hit
        refine ⟨fun e => ?_, fun e => lt _ (h2 e)⟩
        rcases (h1 e).lt_or_eq with t | t
        · exact (lt _ t).le
        exact (eq _ t.symm).symm.le
      free := T.free }
  exact ⟨D, h⟩

def Tile.pad (T : Tile A tag k i n) (C : Family B (Fin n)) :
    Tile (Grid A B) (fun p => tag (p % 2 ^ A.dim)) k i n where
  Key := T.Key × C.Key
  sym x j a := combine A.dim (T.sym x.1 j a) (C.word x.2 j)
  inside x j a ha := by
    obtain ⟨h1, h2⟩ := T.inside x.1 j a ha
    obtain ⟨p, q, _⟩ := valid_combine h1 (C.inside x.2 j)
    refine ⟨p, ?_⟩
    change tag (lo _ _).1 = i
    rw [q, h2]
  move := by
    intro x z j a b y ha hb hy hit
    have e := (hits_split A.dim hit).1
    rw [(valid_combine (T.inside x.1 j _ ha).1 (C.inside x.2 j)).2.1,
      (valid_combine (T.inside z.1 j _ hb).1 (C.inside z.2 j)).2.1] at e
    exact T.move _ _ _ _ _ _ ha hb (valid_split hy).1 e
  free := by
    intro x y z d e hd he hit
    have hs (j : Fin n) :
        Hits (T.sym x.1 j (d j)) (T.sym y.1 j (e j)) (T.sym z.1 j (d j)) ∧
        Hits (C.word x.2 j) (C.word y.2 j) (C.word z.2 j) := by
      have t := hits_split A.dim (hit j)
      have p := (valid_combine (T.inside x.1 j _ (hd j)).1 (C.inside x.2 j)).2
      have q := (valid_combine (T.inside y.1 j _ (he j)).1 (C.inside y.2 j)).2
      have r := (valid_combine (T.inside z.1 j _ (hd j)).1 (C.inside z.2 j)).2
      simpa only [p.1, q.1, r.1, p.2, q.2, r.2] using t
    exact Prod.ext (T.free _ _ _ _ _ hd he (fun j => (hs j).1))
      (C.sep _ _ _ (fun j => (hs j).2))

theorem Offers.pad (a : Offers A tag k i u) (b : Pays B v) (hv : 0 ≤ v) :
    Offers (Grid A B) (fun p => tag (p % 2 ^ A.dim)) k i (u * v) := by
  obtain ⟨c, hc, g⟩ := a
  obtain ⟨d, hd, f⟩ := b
  refine ⟨c * d, one_le_mul_of_one_le_of_one_le hc hd, fun n => ?_⟩
  obtain ⟨T, hT⟩ := g n
  obtain ⟨C, hC⟩ := f n
  refine ⟨T.pad C, ?_⟩
  change _ ≤ _ * (Fintype.card (T.Key × C.Key) : ℝ)
  rw [Fintype.card_prod, Nat.cast_mul, mul_pow, mul_mul_mul_comm c]
  exact mul_le_mul hT hC (by positivity) (by positivity)

end

/-! ## Products of two Hamming balls, including a binary guard -/

namespace Radius

def amount (k : ℕ) := if k < 2 then 1 else vol k (k / 2)
def rejects (k v : ℕ) := if k < 2 then v != 0 else far k v

theorem choose (k : ℕ) :
    ∃ f : Fin (amount k) → Fin (2 ^ k), Function.Injective f ∧
      ∀ x y, ¬rejects k ((f x).val ^^^ (f y).val) := by
  by_cases h : k < 2
  · have hm : amount k = 1 := by unfold amount; exact ite_eq_left h
    rw [hm]
    refine ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, fun x y => ?_⟩
    simp [rejects, h]
  · have hc : Fintype.card (Ball k) = amount k := by rw [amount, ite_eq_right h, card_ball]
    let e := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨fun a => ballValue (e a), fun _ _ g => e.injective (ball_inj g), fun x y => ?_⟩
    rw [rejects, ite_eq_right h]
    exact ball_near _ _

theorem mixed {d k l : ℕ} (p q : ℕ → ℕ)
    (hp : ∀ x, p x < 2 ^ k) (hq : ∀ x, q x < 2 ^ l) :
    ∃ T : Finset (Fin (2 ^ d)),
    2 ^ d * (amount k * amount l) / (2 ^ k * 2 ^ l) ≤ T.card ∧
      ∀ x ∈ T, ∀ y ∈ T,
      (¬rejects k (p x ^^^ p y)) ∧ (¬rejects l (q x ^^^ q y)) := by
  obtain ⟨f, hf, rf⟩ := choose k
  obtain ⟨g, hg, rg⟩ := choose l
  let X := Fin (2 ^ d) × Fin (amount k) × Fin (amount l)
  let Y := Fin (2 ^ k) × Fin (2 ^ l)
  let e : Y ≃ Fin (2 ^ k * 2 ^ l) := Fintype.equivFinOfCardEq (by simp [Y])
  let h (a : X) : Y :=
    (⟨p a.1 ^^^ (f a.2.1).val, Nat.xor_lt_two_pow (hp a.1) (f a.2.1).isLt⟩,
     ⟨q a.1 ^^^ (g a.2.2).val, Nat.xor_lt_two_pow (hq a.1) (g a.2.2).isLt⟩)
  have hm : 2 ^ k * 2 ^ l * (2 ^ d * (amount k * amount l) / (2 ^ k * 2 ^ l)) ≤ Fintype.card X := by
    simp only [X, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_div_le _ _
  obtain ⟨s, he, hs⟩ := common (fun x => (e (h x)).val) (fun x => (e (h x)).isLt)
    (by positivity) hm
  have same (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) :
      (p x.1 ^^^ (f x.2.1).val = p y.1 ^^^ (f y.2.1).val) ∧
      (q x.1 ^^^ (g x.2.2).val = q y.1 ^^^ (g y.2.2).val) := by
    have h1 : h x = h y := e.injective (Fin.ext (he x hx y hy))
    exact ⟨congrArg (fun t : Y => t.1.val) h1, congrArg (fun t : Y => t.2.val) h1⟩
  refine ⟨s.image Prod.fst, ?_, ?_⟩
  · rw [card_image_of_injOn]
    · exact hs
    intro x hx y hy e1
    obtain ⟨a, b⟩ := same x hx y hy
    rw [e1] at a b
    exact Prod.ext e1 (Prod.ext (hf (Fin.ext (cancel a))) (hg (Fin.ext (cancel b))))
  · have flip {u v w z : ℕ} (h : u ^^^ v = w ^^^ z) : u ^^^ w = v ^^^ z := by
      have a := congrArg (fun n => n ^^^ (w ^^^ v)) h
      simpa only [exchange u v, exchange w z, Nat.xor_self, Nat.xor_zero, Nat.zero_xor,
        Nat.xor_comm z v] using a
    intro _ hx _ hy
    obtain ⟨x, hxx, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hyy, rfl⟩ := mem_image.mp hy
    obtain ⟨a, b⟩ := same x hxx y hyy
    rw [flip a, flip b]
    exact ⟨rf _ _, rg _ _⟩

variable {A : Board} {tag : ℕ → ℕ} {k l p i : ℕ}

theorem offer (ok : A.valid (p, 0)) (here : tag p = i)
    (only : ∀ y, tag y = i → p = y) (C D : List ℕ)
    (hc : ∀ c ∈ C, c < 2 ^ k) (hd : ∀ d ∈ D, d < 2 ^ l)
    (prior : ∀ y, tag y < i →
      rejects k (linear C (p ^^^ y)) ∨ rejects l (linear D (p ^^^ y))) :
    Offers A tag .off i (↑(2 ^ A.dim * (amount k * amount l) / (2 ^ k * 2 ^ l) : ℕ) : ℝ) := by
  obtain ⟨T, ht, hr⟩ := mixed (d := A.dim) (linear C) (linear D) (linear_lt hc) (linear_lt hd)
  let f (x : ↥T) (_ : ℕ) : Letter := (p, x.val.val)
  apply Offers.mono (v := (Fintype.card ↥T : ℝ))
    (singleOffer f (fun x a _ => ⟨⟨ok.1, x.val.isLt, ok.2.2⟩, here⟩) ?_)
    (by positivity) (by rw [Fintype.card_coe]; exact_mod_cast ht)
  intro x z a b y _ _ _ hy hit
  have e : y.1 = p ^^^ x.val.val ^^^ z.val.val := hit.2
  refine ⟨fun _ => ?_, by simp [good, marked, Kind.mask]⟩
  rcases hy.lt_or_eq with lt | eq
  · have g := prior y.1 lt
    rw [e, ← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
      linear_xor, linear_xor] at g
    exact (g.elim (hr x x.property z z.property).1 (hr x x.property z z.property).2).elim
  · rw [← only _ eq, Nat.xor_assoc] at e
    have ee := cancel ((Nat.xor_zero p).trans e)
    exact ⟨Subtype.ext (Fin.ext (cancel ((Nat.xor_self _).trans ee))), eq⟩

end Radius

/-! ## Projections with fixed coordinates or pairs of digits -/

/-- Project the high mask. Either take a Hamming ball in the image, or
reserve the low bits for a digit, fixing any remaining bits as guards. -/
structure Slice where
  bits : ℕ
  digit : Kind
  ball : Bool
  cols : List ℕ
  back : List ℕ
  bits2 : ℕ
  cols2 : List ℕ

namespace Slice

variable {A : Board} {tag : ℕ → ℕ} {i p d : ℕ} {L : Slice}

def safe (L : Slice) (w : ℕ) :=
  let v := linear L.cols w
  if L.ball then Radius.rejects L.bits v || Radius.rejects L.bits2 (linear L.cols2 w)
    else (v != 0 && !marked L.digit v)

def test (L : Slice) (d : ℕ) :=
  L.cols.all (fun c => decide (c < 2 ^ L.bits)) &&
    (if L.ball then L.digit == .off && L.cols2.all (fun c => decide (c < 2 ^ L.bits2)) else
      decide (L.digit.count ≤ 2 ^ L.back.length) &&
      L.back.all (fun c => decide (c < 2 ^ d)) &&
      every (fun j => linear L.cols (linear L.back (2 ^ j)) == 2 ^ j) L.back.length)

def weight (L : Slice) (d : ℕ) :=
  if L.ball then 2 ^ d * (Radius.amount L.bits * Radius.amount L.bits2) / (2 ^ L.bits * 2 ^ L.bits2)
    else 2 ^ d / 2 ^ L.bits

theorem lift (ok : A.valid (p, 0)) (here : tag p = i)
    (only : ∀ y, tag y = i → p = y)
    (prior : ∀ y, tag y < i → L.safe (p ^^^ y))
    (h : L.test A.dim) (hb : L.ball = false) :
    Offers A tag L.digit i (↑(2 ^ A.dim / 2 ^ L.bits : ℕ) : ℝ) := by
  simp only [test, hb, Bool.false_eq_true, ite_false, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, every_iff, beq_iff_eq] at h
  obtain ⟨hc, ⟨hc', hr⟩, hs⟩ := h
  obtain ⟨s, he, hl⟩ := common (fun x : Fin (2 ^ A.dim) => linear L.cols x.val)
    (fun _ => linear_lt hc _) (by positivity : 0 < 2 ^ L.bits)
    (by simpa only [Fintype.card_fin] using Nat.mul_div_le (2 ^ A.dim) (2 ^ L.bits))
  let f (x : ↥s) (a : ℕ) : Letter := (p, x.val.val ^^^ linear L.back a)
  have inside (x : ↥s) (a : ℕ) (_ : a < L.digit.count) :
      A.valid (f x a) ∧ tag (f x a).1 = i :=
    ⟨⟨ok.1, Nat.xor_lt_two_pow x.val.isLt (linear_lt hr _), ok.2.2⟩, here⟩
  apply Offers.mono (v := (Fintype.card ↥s : ℝ)) (singleOffer f inside ?_)
    (by positivity) (by rw [Fintype.card_coe]; exact_mod_cast hl)
  intro x z a b y ha hb' _ le hit
  have e : y.1 = p ^^^ (x.val.val ^^^ linear L.back a) ^^^
      (z.val.val ^^^ linear L.back b) := hit.2
  have v : linear L.cols (p ^^^ y.1) = a ^^^ b := by
    rw [e, ← Nat.xor_assoc, ← Nat.xor_assoc p p, Nat.xor_self, Nat.zero_xor,
      linear_xor, linear_xor, linear_xor, inv_linear _ _ hs (ha.trans_le hc'),
      inv_linear _ _ hs (hb'.trans_le hc'), he x x.property z z.property, exchange,
      Nat.xor_self, Nat.zero_xor]
  rcases le.lt_or_eq with lt | eq
  · have t := prior y.1 lt
    simp only [safe, hb, Bool.false_eq_true, ite_false, v, Bool.and_eq_true,
      bne_iff_ne, Bool.not_eq_true'] at t
    exact ⟨fun g => (t.1 (by rw [g, Nat.xor_self])).elim,
      fun g => Bool.false_ne_true (t.2.symm.trans g)⟩
  have hy := only y.1 eq
  rw [← hy, Nat.xor_self, linear_zero] at v
  have e' : x.val.val ^^^ linear L.back a = z.val.val ^^^ linear L.back b := by
    have hh := hy.trans e
    rw [Nat.xor_assoc] at hh
    have hv := cancel ((Nat.xor_zero p).trans hh)
    exact (cancel (hv.symm.trans (Nat.xor_self _).symm)).symm
  constructor
  · intro g
    subst b
    rw [Nat.xor_comm, Nat.xor_comm z.val.val] at e'
    exact ⟨Subtype.ext (Fin.ext (cancel e')), eq⟩
  · rw [good, ← v]
    have t : ∀ k : Kind, marked k 0 = false := by intro k; cases k <;> decide
    rw [t]
    decide

theorem offer (ok : A.valid (p, 0)) (here : tag p = i)
    (only : ∀ y, tag y = i → p = y)
    (prior : ∀ y, tag y < i → L.safe (p ^^^ y))
    (h : L.test A.dim) :
    Offers A tag L.digit i (L.weight A.dim : ℝ) := by
  cases hb : L.ball with
  | false =>
    rw [weight, hb]
    exact lift ok here only prior h hb
  | true =>
    simp only [test, hb, ite_true, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    rw [weight, hb, ite_eq_left rfl, h.2.1]
    exact Radius.offer ok here only L.cols L.cols2 h.1 h.2.2 (fun y hy => by
      simpa only [safe, hb, ite_true, Bool.or_eq_true] using prior y hy)

end Slice

/-! ## A core parity set followed by extra labels -/

/-- A set of parity labels X, followed by singleton classes. In the
larger alphabet A these classes can also pay for six-bit slots of X × X. -/
structure Stage where
  d : ℕ
  r : ℕ
  idx : ℕ → ℕ
  atP : ℕ → ℕ
  next : ℕ → Slice

namespace Stage

def X (S : Stage) : Board := ⟨S.d, fun p => S.idx p = 0⟩
def A (S : Stage) : Board := ⟨S.d, fun p => S.idx p ≤ S.r⟩
def tag (S : Stage) (p : ℕ) := if p < 2 ^ S.d then S.idx p else S.r + 1

def test (S : Stage) (i : ℕ) :=
  let f := S.next i
  let p := S.atP i
  decide (p < 2 ^ S.d) && (S.idx p == i + 1) && f.test S.d &&
    every (fun y => let j := S.idx y
      ((j != i + 1) || (p == y)) && (decide (i + 1 ≤ j) || f.safe (p ^^^ y))) (2 ^ S.d)

variable {S : Stage} {B : Board} {i : ℕ} {v : ℝ}

theorem zero (h0 : S.idx 0 = 0) : S.A.valid (0, 0) ∧ S.X.valid (0, 0) :=
  by simp [A, X, Board.valid, h0]

theorem start (h : Pays (Grid S.X B) v) :
    Offers (Grid S.A B) (fun p => S.tag (p % 2 ^ S.d)) .off 0 v := by
  apply pull h id
  · intro x hx
    have e : S.idx (x.1 % 2 ^ S.d) = 0 := hx.2.2.1
    exact ⟨⟨hx.1, hx.2.1, e.le.trans (Nat.zero_le _), hx.2.2.2⟩, by
      simp [tag, Nat.mod_lt _ (show 0 < 2 ^ S.d by positivity), e]⟩
  exact fun _ _ _ _ _ _ h => h

theorem offer (hi : i < S.r) (h : S.test i) :
    Offers S.A S.tag (S.next i).digit (i + 1) ((S.next i).weight S.d : ℝ) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, every_iff,
    Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨hp, hp'⟩, ht⟩, e⟩ := h
  refine Slice.offer (p := S.atP i)
    ⟨hp, by change 0 < 2 ^ S.d; positivity, hp'.le.trans hi⟩
    (by rw [tag, ite_eq_left hp, hp']) ?_ ?_ ht
  · intro y hy
    unfold tag at hy
    split at hy
    · rename_i t
      exact (e y t).1.resolve_left (not_not.mpr hy)
    omega
  · intro y hy
    unfold tag at hy
    split at hy
    · rename_i t
      exact (e y t).2.resolve_left (not_le_of_gt hy)
    omega

def menu (S : Stage) (x : ℕ) : ℕ → Cost
  | 0 => ⟨.off, x⟩
  | i + 1 => ⟨(S.next i).digit, (S.next i).weight S.d * Q⟩

def check (S : Stage) (x t : ℕ) :=
  rich (S.menu x) (S.r + 1) &&
    decide (t * Q < total (fun i => (S.menu x i).price) (S.r + 1))

theorem advance (a : Aux coins) (h0 : S.idx 0 = 0) (ok : segment S.test 0 S.r)
    {x t : ℕ} (check : S.check x t) {s : ℝ} (hs : 0 < s) (hb : B.valid (0, 0))
    (b : Pays B s) (c : Pays (Grid S.X B) (s * (x / (Q : ℝ))))
    (ht : 1 ≤ s * (t / (Q : ℝ))) :
    Pays (Grid S.A B) (s * (t / (Q : ℝ))) := by
  obtain ⟨rich', num⟩ := Bool.and_eq_true_iff.mp check
  have h := of_decide_eq_true num
  have base : (Grid S.A B).valid (0, 0) := by
    simpa [combine] using (valid_combine (zero h0).1 hb).1
  apply payCost (tag := fun p => S.tag (p % 2 ^ S.d)) a base (Nat.succ_pos _)
    (S.menu x) rich' hs qp _ ht
  · rw [← mul_div_assoc, lt_div_iff₀ (mul_pos qp qp), div_mul_eq_mul_div,
        ← mul_assoc, mul_div_cancel_right₀ _ qp.ne', mul_assoc]
    have e : (t : ℝ) * Q < total (fun i => (S.menu x i).price) (S.r + 1) := by
      exact_mod_cast h
    exact mul_lt_mul_of_pos_left e hs
  intro j hj
  cases j with
  | zero =>
    rw [menu]
    simpa only [mul_div_assoc] using start c
  | succ j =>
    have hj' : j < S.r := by omega
    have p := (offer hj' (cover ok _ hj')).pad b hs.le
    rw [menu]
    simp only [Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ qp.ne']
    rw [mul_comm]
    exact p

end Stage

/-! ## Covering the grid of core labels -/

/-- A list of cells of Y × X, sitting in A × X. A designated group comes first.
The remaining cells on the list use individual binary projections. -/
structure Panel where
  S : Stage
  modulus : ℕ
  paired : ℕ
  spanEnd : ℕ
  n : ℕ
  point : ℕ → ℕ
  inv : List ℕ
  row : ℕ → Slice

namespace Panel

def D (G : Panel) := G.S.d + G.S.d
def N (G : Panel) := G.spanEnd + 1 + G.n
def board (G : Panel) := Grid G.S.A G.S.X

noncomputable def pos (G : Panel) (p : ℕ) :=
  open Classical in
  if h : ∃ j < G.N, G.point j = p then h.choose else G.N

noncomputable def tag (G : Panel) (p : ℕ) :=
  let t := G.S.idx (p % 2 ^ G.S.d)
  if t ≤ G.paired then G.pos p - G.spanEnd else G.n + (t - G.paired)

def valid (G : Panel) :=
  every (fun j =>
    decide (G.point j < 2 ^ G.D) &&
      decide (G.S.idx (G.point j % 2 ^ G.S.d) ≤ G.paired ∧ G.paired ≤ G.S.r) &&
      (G.S.idx (G.point j / 2 ^ G.S.d) == 0)) G.N &&
  uniqueBelow (fun j => G.point j % G.modulus) G.N 0 &&
  every (fun j => linear G.inv (G.point 0 ^^^ G.point (j + 1)) == 2 ^ j) G.D

variable {G : Panel} {x i j : ℕ}

structure Sound (G : Panel) : Prop where
  bound : ∀ j < G.N, G.point j < 2 ^ G.D
  low : ∀ j < G.N, G.S.idx (G.point j % 2 ^ G.S.d) ≤ G.paired ∧ G.paired ≤ G.S.r
  high : ∀ j < G.N, G.S.idx (G.point j / 2 ^ G.S.d) = 0
  inj : ∀ j < G.N, ∀ i < G.N, G.point j = G.point i → j = i
  inverse : ∀ j < G.D, linear G.inv (G.point 0 ^^^ G.point (j + 1)) = 2 ^ j

theorem sound (h : G.valid) : G.Sound := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, every_iff] at h
  exact ⟨fun j hj => (h.1.1 j hj).1.1, fun j hj => (h.1.1 j hj).1.2,
    fun j hj => (h.1.1 j hj).2, fun j hj i hi v =>
    (uniqueBelow_ok h.1.2).2 j hj i hi (congrArg (· % G.modulus) v), h.2⟩

theorem Sound.point_ok (h : G.Sound) (hj : j < G.N) : G.board.valid (G.point j, 0) :=
  ⟨h.bound _ hj, by change 0 < 2 ^ G.D; positivity,
    (h.low _ hj).1.trans (h.low _ hj).2, h.high _ hj⟩

theorem Sound.here (h : G.Sound) (hj : j < G.N) : G.tag (G.point j) = j - G.spanEnd := by
  have e : ∃ i < G.N, G.point i = G.point j := ⟨j, hj, rfl⟩
  simp only [tag, ite_eq_left (h.low _ hj).1, pos, dite_eq_left e]
  rw [h.inj _ e.choose_spec.1 _ hj e.choose_spec.2]

theorem early (hj : j < G.N) (h : G.tag x < j - G.spanEnd) :
    ∃ k < j, G.point k = x := by
  unfold tag pos at h
  unfold N at hj
  dsimp only at h
  split at h
  · split at h
    · rename_i e
      exact ⟨e.choose, by omega, e.choose_spec.2⟩
    unfold N at h
    omega
  omega

theorem unique (hj : j < G.N) (hp : G.spanEnd < j) (h : G.tag x = j - G.spanEnd) :
    G.point j = x := by
  unfold tag pos at h
  unfold N at hj
  dsimp only at h
  split at h
  · split at h
    · rename_i e
      rw [← show e.choose = j by omega]
      exact e.choose_spec.2
    unfold N at h
    omega
  omega

theorem Sound.tree (h : G.Sound) (hd : G.spanEnd = G.D)
    {u : ℝ} (hu : Pays (Basis (G.D)) u) :
    Offers (G.board) G.tag .off 0 u := by
  refine affineBasis G.point G.inv h.inverse ?_ hu
  intro i hi
  have hin : i < G.N := by unfold N; omega
  exact ⟨h.point_ok hin, (h.here hin).trans (Nat.sub_eq_zero_of_le (hd.symm ▸ hi))⟩

def test (G : Panel) (i : ℕ) :=
  let t := G.spanEnd + 1 + i
  (G.row i).test G.D &&
  every (fun j => (G.row i).safe (G.point t ^^^ G.point j)) t

theorem Sound.offer (h : G.Sound) (hi : i < G.n) (hv : G.test i) :
    Offers G.board G.tag (G.row i).digit (i + 1) ((G.row i).weight G.D : ℝ) := by
  let j := G.spanEnd + 1 + i
  have hj : j < G.N := by unfold j N; omega
  have hp : G.spanEnd < j := by unfold j; omega
  rw [← show j - G.spanEnd = i + 1 by omega]
  refine Slice.offer (h.point_ok hj) (h.here hj) (fun _ => unique hj hp)
    ?_ (Bool.and_eq_true_iff.mp hv).1
  intro y hy
  obtain ⟨l, hl, rfl⟩ := early hj hy
  exact every_iff.mp (Bool.and_eq_true_iff.mp hv).2 l hl

def inner (G : Panel) : Stage where
  d := G.D
  r := 0
  idx x := if every (fun j => x != G.point 0 ^^^ G.point j) (G.spanEnd + 1) then 1 else 0
  atP _ := 0
  next _ := ⟨0, .off, false, [], [], 0, []⟩

theorem inner_mem (G : Panel) (x : ℕ) :
    G.inner.idx x = 0 ↔ ∃ j ≤ G.spanEnd, x = G.point 0 ^^^ G.point j := by
  change (if every (fun j => x != G.point 0 ^^^ G.point j) (G.spanEnd + 1) then 1 else 0) = 0 ↔ _
  simp only [every_iff, bne_iff_ne, Nat.lt_succ_iff]
  split
  · rename_i h
    exact iff_of_false (by decide) fun ⟨j, hj, e⟩ => h j hj e
  · rename_i h
    push Not at h
    exact iff_of_true rfl h

theorem Sound.initial (h : G.Sound) {u : ℝ} (pay : Pays G.inner.X u) :
    Offers G.board G.tag .off 0 u := by
  let f := fun x : Letter => (G.point 0 ^^^ x.1, x.2)
  apply pull pay f
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := (G.inner_mem x.1).mp hx.2.2
    have hj' : j < G.N := by unfold N; omega
    have he : (f x).1 = G.point j := by
      simp only [f, hxj, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have w := h.point_ok hj'
    exact ⟨⟨he.symm ▸ w.1, hx.2.1, he.symm ▸ w.2.2⟩,
      he.symm ▸ (h.here hj').trans (Nat.sub_eq_zero_of_le hj)⟩
  · intro x y z _ _ _ e
    dsimp only [Hits, f] at e
    rw [Nat.xor_assoc, Nat.xor_assoc] at e
    exact ⟨cancel e.1, (cancel e.2).trans (Nat.xor_assoc _ _ _).symm⟩

end Panel

/-! ## The mixed recurrence for a pair of blocks -/

namespace Panel

def menu (G : Panel) (child x : ℕ) : ℕ → Cost
  | 0 => ⟨.off, child⟩
  | j + 1 =>
    if j < G.n then ⟨(G.row j).digit, (G.row j).weight G.D * Q⟩
    else
      let t := G.S.next (j - G.n + G.paired)
      ⟨t.digit, t.weight G.S.d * x⟩

def count (G : Panel) := G.n + (G.S.r - G.paired) + 1

def check (G : Panel) (child x t u : ℕ) :=
  let l := G.menu child x
  decide (Q ≤ x ∧ x ≤ t ∧ Q ≤ u ∧ u < t) &&
  G.S.check x t && rich l G.count &&
  decide (t * x < total (fun i => (l i).price) G.count)

variable {B : Board} {G : Panel} {i x t child : ℕ} {s : ℝ}

theorem finalRows (j : ℕ) (jp : G.paired ≤ j) (hj : j < G.S.r) (ok : G.S.test j)
    (hs : 0 ≤ s) (p : Pays (Grid G.S.X B) s) :
    Offers (Grid G.board B) (fun a => G.tag (a % 2 ^ G.D)) (G.S.next j).digit
      (G.n + (j + 1 - G.paired)) ((G.S.next j).weight G.S.d * s) := by
  have small : 2 ^ G.S.d ∣ 2 ^ G.D := pow_dvd_pow 2 (Nat.le_add_right _ _)
  have eq (v : ℕ) : G.S.tag (v % 2 ^ G.S.A.dim) = G.S.idx (v % 2 ^ G.S.d) :=
    ite_eq_left (Nat.mod_lt _ (by positivity))
  unfold board
  rw [grid_assoc]
  apply ((Stage.offer hj ok).pad p hs).relabel
  · intro y hy
    rw [eq] at hy
    simp only [tag, Nat.mod_mod_of_dvd y small, hy]
    split <;> omega
  · intro y hy
    rw [eq] at hy
    simp only [tag, Nat.mod_mod_of_dvd y small]
    split <;> omega

theorem advance (a : Aux coins) (h0 : G.S.idx 0 = 0) (ok : segment G.S.test 0 G.S.r)
    (h : G.Sound) (hl : segment G.test 0 G.n)
    (childPay : Pays G.inner.X (child / (Q : ℝ)))
    (hr : rich (G.menu child x) G.count)
    (num : t * x < total (fun i => (G.menu child x i).price) G.count)
    (hs : 0 < s) (hb : B.valid (0, 0)) (b : Pays B s)
    (c : Pays (Grid G.S.X B) (s * (x / (Q : ℝ))))
    (ht : 1 ≤ s * (t / (Q : ℝ)) * (x / (Q : ℝ))) :
    Pays (Grid G.S.X (Grid G.S.A B)) (s * (t / (Q : ℝ)) * (x / (Q : ℝ))) := by
  have hq := qp
  have base : (Grid G.board B).valid (0, 0) := by
    have e := Stage.zero h0
    simpa [board, combine] using (valid_combine (valid_combine e.1 e.2).1 hb).1
  apply Pays.flip
  apply payCost (tag := fun p => G.tag (p % 2 ^ G.D)) a base
    (show 0 < G.count by unfold count; omega) (G.menu child x) hr hs qp _ ht
  · rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc, div_lt_div_iff_of_pos_right (mul_pos qp qp)
        ]
    apply mul_lt_mul_of_pos_left _ hs
    exact_mod_cast num
  intro j hj
  cases j with
  | zero =>
    rw [menu]
    have e := (h.initial childPay).pad b hs.le
    simp only [mul_div_assoc]
    rw [mul_comm]
    exact e
  | succ j =>
    by_cases small : j < G.n
    · rw [menu, ite_eq_left small]
      have e := (h.offer small (cover hl _ small)).pad b hs.le
      simp only [Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ qp.ne']
      rw [mul_comm]
      exact e
    · rw [menu, ite_eq_right small]
      have lt : j - G.n + G.paired < G.S.r := by unfold count at hj; omega
      have e := finalRows (j - G.n + G.paired) (by omega) lt (cover ok _ lt) (by positivity) c
      rw [show G.n + (j - G.n + G.paired + 1 - G.paired) = j + 1 by omega] at e
      simp only [Nat.cast_mul, mul_div_assoc]
      rw [mul_left_comm]
      exact e

/-- Convert the grid and the trailing slices to a lower bound on A. -/
theorem recurse (a : Aux coins) (h0 : G.S.idx 0 = 0) (ok : segment G.S.test 0 G.S.r)
    (h : G.valid) (hl : segment G.test 0 G.n)
    (childPay : Pays G.inner.X (child / (Q : ℝ))) {u : ℕ}
    (num : G.check child x t u) :
    Pays G.S.A (u / (Q : ℝ)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at num
  obtain ⟨⟨⟨⟨hx, hxt, hu, hut⟩, st⟩, r⟩, m⟩ := num
  have px : 1 ≤ x / (Q : ℝ) := (one_le_div qp).mpr (by exact_mod_cast hx)
  have xt : x / (Q : ℝ) ≤ t / (Q : ℝ) :=
    (div_le_div_iff_of_pos_right qp).mpr (by exact_mod_cast hxt)
  obtain ⟨ha, hy⟩ := Stage.zero h0
  apply two_state ha hy px xt ((one_le_div qp).mpr (by exact_mod_cast hu))
    ((div_lt_div_iff_of_pos_right qp).mpr (by exact_mod_cast hut))
  intro B hb s hs hsp b c
  have e := hsp.trans (mul_le_mul_of_nonneg_left xt hs.le)
  exact ⟨Stage.advance a h0 ok st hs hb b c e,
    advance a h0 ok (sound h) hl childPay r m hs hb b c
      (one_le_mul_of_one_le_of_one_le e px)⟩

def baseCheck (G : Panel) (child u : ℕ) :=
  let l := G.menu child 0
  rich l (G.n + 1) && decide (Q ≤ u) &&
    decide (u ^ 2 < total (fun i => (l i).price) (G.n + 1))

theorem base (a : Aux coins) (h0 : G.S.idx 0 = 0) (empty : G.S.r = 0)
    (hd : G.spanEnd = G.D) (h : G.valid) (hl : segment G.test 0 G.n)
    (childPay : Pays (Basis G.D) (child / (Q : ℝ))) {u : ℕ}
    (num : G.baseCheck child u) : Pays G.S.X (u / (Q : ℝ)) := by
  have hs := sound h
  simp only [baseCheck, Bool.and_eq_true, decide_eq_true_eq] at num
  have hu : 1 ≤ u / (Q : ℝ) := (one_le_div qp).mpr (by exact_mod_cast num.1.2)
  have endpt := Stage.zero h0
  have base : G.board.valid (0, 0) := by
    simpa [board, combine] using (valid_combine endpt.1 endpt.2).1
  apply Pays.sqrt endpt.2 hu
  have active : G.S.A = G.S.X := by simp [Stage.A, Stage.X, empty]
  rw [← active] -- both axes use the same labels
  have eq : Grid G.S.A G.S.A = G.board := by rw [board, active]
  rw [eq]
  apply payCost (tag := G.tag) a base (by omega : 0 < G.n + 1)
    (G.menu child 0) num.1.1 (S := 1) one_pos qp _ (one_le_pow₀ hu)
  · rw [one_mul, div_pow, sq (Q : ℝ), div_lt_div_iff_of_pos_right (mul_pos qp qp)]
    exact_mod_cast num.2
  intro j hj
  cases j with
  | zero =>
    rw [one_mul]
    exact hs.tree hd childPay
  | succ j =>
    rw [one_mul, menu, ite_eq_left (show j < G.n by omega)]
    simp only [Nat.cast_mul, mul_div_cancel_right₀ _ qp.ne']
    exact hs.offer (show j < G.n by omega) (cover hl _ (by omega))

end Panel

/-! ## Checking both axes before pairing projected values -/

namespace Panel

/-- Factor the grid labels as XORs of two axis points. This lets us
project the much shorter list of axis points just once per row. -/
structure Cache where
  k : ℕ
  base : ℕ → ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ

namespace Cache

def valid (C : Cache) (G : Panel) :=
  every (fun j => decide (C.left j < C.k ∧ C.right j < C.k) &&
    (G.point j == C.base (C.left j) ^^^ C.base (C.right j))) G.N

/-- Store the projected axis points in consecutive fields of width d.
We check each field against the original map before using it. -/
def pack (C : Cache) (d : ℕ) (cols : List ℕ) : ℕ :=
  (List.range C.k).foldr (fun j v => linear cols (C.base j) + (v <<< d)) 0

def check (C : Cache) (d : ℕ) (tape : ℕ) (cols : List ℕ) :=
  every (fun j => get d tape j == linear cols (C.base j)) C.k

def read (C : Cache) (d tape j : ℕ) :=
  get d tape (C.left j) ^^^ get d tape (C.right j)

def scan (C : Cache) (G : Panel) (i : ℕ) :=
  let s := G.row i
  let t := G.spanEnd + 1 + i
  let a := C.pack s.bits s.cols
  let b := C.pack s.bits2 s.cols2
  let v := C.read s.bits a
  let w := C.read s.bits2 b
  s.test G.D &&
    C.check s.bits a s.cols &&
    C.check s.bits2 b s.cols2 &&
    every (fun j => let u := v t ^^^ v j
      if s.ball then Radius.rejects s.bits u || Radius.rejects s.bits2 (w t ^^^ w j)
        else (u != 0 && !marked s.digit u)) t

theorem exact_read {G : Panel} {C : Cache} {cols : List ℕ} {d tape j : ℕ}
    (h : C.valid G) (v : C.check d tape cols) (hj : j < G.N) :
    C.read d tape j = linear cols (G.point j) := by
  have e := every_iff.mp h j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  unfold read
  rw [e.2, linear_xor, eq_of_beq (every_iff.mp v _ e.1.1), eq_of_beq (every_iff.mp v _ e.1.2)]

theorem checked {G : Panel} {C : Cache} (h : C.valid G)
    (r : segment (C.scan G) 0 G.n) : segment G.test 0 G.n := by
  apply every_iff.mpr
  intro i hi
  have hn : i < G.n := by omega
  rw [Nat.zero_add]
  have t := cover r _ hn
  simp only [scan, Bool.and_eq_true] at t
  obtain ⟨⟨⟨b, e⟩, f⟩, g⟩ := t
  apply Bool.and_eq_true_iff.mpr
  refine ⟨b, every_iff.mpr ?_⟩
  intro j hj
  have p := every_iff.mp g j hj
  have hx : G.spanEnd + 1 + i < G.N := by unfold N; omega
  have hy := hj.trans hx
  rw [exact_read h e hx, exact_read h e hy, exact_read h f hx, exact_read h f hy] at p
  simpa only [Slice.safe, linear_xor] using p

end Cache

end Panel

end Z4ThreeTerm.Rec
