module

public import F2Corners.Growth
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Ring

/-!
# Recycling three pair labels

An auxiliary code has three labels besides its physical coordinates.
Each label is compared on its own pair of roles. A step consumes the
labels of two old codes in succession. It returns three new labels with
the same total budget.

We iterate a single finite step with more copies, keeping all rounding
outside the recursion. In particular no uniform estimate on the loss
in a growing sequence of type classes is needed.
-/

@[expose] public section
noncomputable section
namespace F2Corners

open Fintype Real

/-- All log cardinalities in the proof are in nats. -/
def size (I : Type) [Fintype I] := log (card I)

@[simp] lemma size_prod (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] :
    size (I × J) = size I + size J := by
  unfold size
  rw [card_prod, Nat.cast_mul, log_mul (by positivity) (by positivity)]

@[simp] lemma size_pow (I : Type) [Fintype I] (k : ℕ) :
    size (Fin k → I) = k * size I := by
  simp only [size, card_fun, card_fin, Nat.cast_pow, log_pow]

lemma card_of_size_le {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (h : size I ≤ size J) : card I ≤ card J :=
  Nat.cast_le.mp ((log_le_log_iff (by positivity) (by positivity)).mp h)

abbrev Triple (A : Type) := A × A × A

namespace Triple
variable {A B : Type}

/-- Compare x on 12, y on 13 and z on 23. -/
def link (u v w : Triple A) : Prop := u.1 = v.1 ∧ u.2.1 = w.2.1 ∧ v.2.2 = w.2.2

def map (f : A → B) (u : Triple A) : Triple B := (f u.1, f u.2.1, f u.2.2)

lemma inj {f : A → B} (hf : Function.Injective f) {u v w : Triple A}
    (h : link (map f u) (map f v) (map f w)) : link u v w :=
  ⟨hf h.1, hf h.2.1, hf h.2.2⟩

def pack {J : Type} (f : J → Triple A) : Triple (J → A) :=
  (fun j => (f j).1, fun j => (f j).2.1, fun j => (f j).2.2)

lemma unpack {J : Type} {u v w : J → Triple A}
    (h : link (pack u) (pack v) (pack w)) (j : J) : link (u j) (v j) (w j) :=
  ⟨congrFun h.1 j, congrFun h.2.1 j, congrFun h.2.2 j⟩

lemma link_of_unpack {J : Type} {u v w : Triple (J → A)}
    (h : ∀ j, link (map (· j) u) (map (· j) v) (map (· j) w)) : link u v w :=
  ⟨funext fun j => (h j).1, funext fun j => (h j).2.1, funext fun j => (h j).2.2⟩

end Triple

namespace Block
variable {I : Type}

/-- Parallel copies on disjoint coordinates. -/
def pow (P : Block I) (k : ℕ) : Block (Fin k → I) where
  K := Fin k × P.K
  x u j := P.x (u j.1) j.2
  y u j := P.y (u j.1) j.2
  z u j := P.z (u j.1) j.2
  sum u := funext fun j => congrFun (P.sum (u j.1)) j.2

@[simp] lemma len_pow (P : Block I) (k : ℕ) : (P.pow k).len = k * P.len := by
  change card (Fin k × P.K) = k * card P.K
  rw [card_prod, card_fin]

lemma test_pow {P : Block I} {k : ℕ} {u v w}
    (h : (P.pow k).test u v w) (j : Fin k) : P.test (u j) (v j) (w j) :=
  ⟨funext fun s => congrFun h.1 (j, s), funext fun s => congrFun h.2.1 (j, s),
    funext fun s => congrFun h.2.2 (j, s)⟩

end Block

/-- A finite nonempty code with one label in L for each of the three pairs. -/
structure Aux (L : Type) where
  I : Type
  [fin : Fintype I]
  [pos : Nonempty I]
  phys : Block I
  tag : I → Triple L
  indep : ∀ i j k, phys.test i j k → Triple.link (tag i) (tag j) (tag k) → i = j ∧ i = k

attribute [instance] Aux.fin Aux.pos

namespace Aux

variable {A B : Type}

/-- Excess log size over the physical rate. -/
def gain (C : Aux A) := size C.I - C.phys.len * rate

lemma bound [Fintype A] [Nonempty A] (C : Aux A) : C.gain ≤ 3 * size A := by
  classical
  have hc : card C.I ≤ card (Triple A) * maxSize C.phys.len := by
    by_contra! h
    obtain ⟨l, hl⟩ := exists_lt_card_fiber_of_mul_lt_card C.tag h
    let S := {i : C.I // C.tag i = l}
    have b := (C.phys.pull (Subtype.val : S → C.I)).bound (by
      intro i j k hp
      have g := C.indep i j k hp (by rw [i.property, j.property, k.property]; exact ⟨rfl,rfl,rfl⟩)
      exact ⟨Subtype.ext g.1, Subtype.ext g.2⟩)
    exact hl.not_ge ((card_subtype _).symm.le.trans b)
  have h := log_le_log (by positivity : (0 : ℝ) < card C.I) (Nat.cast_le.mpr hc)
  have := maxSize_pos C.phys.len
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h
  change size C.I ≤ size (A × A × A) + _ at h
  rw [size_prod, size_prod] at h
  unfold gain
  linarith [maxSize_log C.phys.len]

def relabel (C : Aux A) (e : A ↪ B) : Aux B where
  I := C.I
  phys := C.phys
  tag i := Triple.map e (C.tag i)
  indep i j k h t := C.indep i j k h (Triple.inj e.injective t)

def pow (C : Aux A) (m : ℕ) : Aux (Fin m → A) where
  I := Fin m → C.I
  phys := C.phys.pow m
  tag u := Triple.pack fun j => C.tag (u j)
  indep u v w h t := by
    have g (j : Fin m) := C.indep (u j) (v j) (w j) (Block.test_pow h j) (Triple.unpack t j)
    exact ⟨funext fun j => (g j).1, funext fun j => (g j).2⟩

@[simp] lemma gain_pow (C : Aux A) (m : ℕ) : (C.pow m).gain = m * C.gain := by
  change size (Fin m → C.I) - (C.phys.pow m).len * rate = _
  rw [size_pow, Block.len_pow, Nat.cast_mul, gain]
  ring

def trivial (a : A) : Aux A where
  I := Unit
  phys := ⟨Empty, 0, 0, 0, fun _ => zero_add _⟩
  tag _ := (a, a, a)
  indep _ _ _ _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

@[simp] lemma gain_trivial (a : A) : (trivial a).gain = 0 := by
  change size Unit - (card Empty : ℝ) * rate = 0
  simp [size]

end Aux

/-- A two-stage construction. The first group of shifts can be read on
its designated pairs. Once the old code has made those shifts common,
one can read the second group. With both groups common, the new filling
is determined. -/
structure Step (A B : Type) where
  I : Type
  [fin : Fintype I]
  [pos : Nonempty I]
  phys : Block (I × Triple A × Triple B)
  tag : I → Triple (A × B)
  first : ∀ i j k a b c d e f,
    phys.test (i, a, d) (j, b, e) (k, c, f) →
    Triple.link (tag i) (tag j) (tag k) → Triple.link a b c
  second : ∀ i j k a d e f,
    phys.test (i, a, d) (j, a, e) (k, a, f) →
    Triple.link (tag i) (tag j) (tag k) → Triple.link d e f
  last : ∀ i j k a d,
    phys.test (i, a, d) (j, a, d) (k, a, d) →
    Triple.link (tag i) (tag j) (tag k) → i = j ∧ i = k

attribute [instance] Step.fin Step.pos

namespace Step
variable {A B : Type} (S : Step A B) (m : ℕ)
  (C : Aux (Fin m → A)) (D : Aux (Fin m → B))

def gain := size S.I - S.phys.len * rate

def inputs (u : C.I × D.I × (Fin m → S.I)) (j : Fin m) :=
  (u.2.2 j, Triple.map (· j) (C.tag u.1), Triple.map (· j) (D.tag u.2.1))

/-- Apply m copies of a step. Each old code may span all m copies. -/
def applyTo : Aux (Fin m → A × B) where
  I := C.I × D.I × (Fin m → S.I)
  phys := (C.phys.pull Prod.fst).join <|
    (D.phys.pull fun u => u.2.1).join <| (S.phys.pow m).pull (S.inputs m C D)
  tag u := Triple.pack fun j => S.tag (u.2.2 j)
  indep := by
    rintro ⟨a, b, i⟩ ⟨c, d, j⟩ ⟨e, f, k⟩ h t
    obtain ⟨ha, h⟩ := Block.test_join h
    obtain ⟨hb, h⟩ := Block.test_join h
    have p := Block.test_pow (P := S.phys) (k := m)
      (u := S.inputs m C D (a,b,i)) (v := S.inputs m C D (c,d,j))
      (w := S.inputs m C D (e,f,k)) h
    have q (r : Fin m) : Triple.link (S.tag (i r)) (S.tag (j r)) (S.tag (k r)) :=
      Triple.unpack t r
    obtain ⟨rfl, rfl⟩ := C.indep a c e ha <| Triple.link_of_unpack fun r =>
      S.first (i r) (j r) (k r) _ _ _ _ _ _ (p r) (q r)
    obtain ⟨rfl, rfl⟩ := D.indep b d f hb <| Triple.link_of_unpack fun r =>
      S.second (i r) (j r) (k r) _ _ _ _ (p r) (q r)
    have g (r : Fin m) := S.last (i r) (j r) (k r) _ _ (p r) (q r)
    have : i = j := funext fun r => (g r).1
    have : i = k := funext fun r => (g r).2
    subst j k
    exact ⟨rfl, rfl⟩

lemma apply_gain : (S.applyTo m C D).gain = C.gain + D.gain + m * S.gain := by
  rw [Aux.gain, show size (S.applyTo m C D).I = size (C.I × D.I × (Fin m → S.I)) from rfl,
    size_prod, size_prod, size_pow]
  simp only [Aux.gain, applyTo, Block.len_join, Block.len_pull, Block.len_pow, Nat.cast_add,
    Nat.cast_mul, gain]
  ring

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {a b : ℕ}

/-- The induction invariant is exact. We allocate a copies of the old
code to stage one and b to stage two, placing their labels in k(a+b)
new batches. The shapes of the two arrays of bits agree in cardinality. -/
private lemma iterate (ha : card A = 2 ^ a) (hb : card B = 2 ^ b) (hp : 0 < a+b)
    (n : ℕ) : ∃ k : ℕ, 0 < k ∧ ∃ E : Aux (Fin k → A × B), E.gain = k * (n * S.gain) := by
  induction n with
  | zero => exact ⟨1, by decide, Aux.trivial (Classical.arbitrary _), by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, E, hE⟩ := ih
    have slot (U : Type) [Fintype U] (u : ℕ) (hu : card U = 2 ^ u) :
        Nonempty ((Fin u → Fin k → A × B) ↪ (Fin (k * (a+b)) → U)) := by
      apply Function.Embedding.nonempty_of_card_le
      simp only [card_fun, card_fin, card_prod, ha, hb, hu, ← pow_add, ← pow_mul]
      apply le_of_eq
      congr 1
      ring
    obtain ⟨f⟩ := slot A a ha
    obtain ⟨g⟩ := slot B b hb
    refine ⟨k * (a+b), Nat.mul_pos hk hp,
      S.applyTo _ ((E.pow a).relabel f) ((E.pow b).relabel g), ?_⟩
    rw [apply_gain]
    change (E.pow a).gain + (E.pow b).gain + _ = _
    rw [Aux.gain_pow, Aux.gain_pow, hE]
    push_cast
    ring

/-- No such construction can have a positive gain. Otherwise iteration
would eventually exceed the cost of fixing the last three labels. -/
lemma bound (ha : card A = 2 ^ a) (hb : card B = 2 ^ b) (hp : 0 < a+b) :
    size S.I ≤ S.phys.len * rate := by
  by_contra! h
  have hpos : 0 < S.gain := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * size (A × B) / S.gain)
  obtain ⟨k, hk, E, hE⟩ := S.iterate ha hb hp n
  have he := E.bound
  rw [hE, size_pow] at he
  have := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hn) (Nat.cast_pos.mpr hk)
  linarith

end Step
end F2Corners
