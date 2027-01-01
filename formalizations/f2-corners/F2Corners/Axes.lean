module

public import F2Corners.Sampling
public import F2Corners.Batch

/-!
# Assembling the three shared strings

The symbol on each axis has a four-bit color. The cardinality of a list
of possible symbols of a given color is reduced by the number of rivals
on the complementary pair of axes. The rigidity hypothesis concerns
all three pair marginals, including possible assemblies outside the
support of the original table.
-/

@[expose] public section
noncomputable section
namespace F2Corners

open scoped Classical
open Fintype Real Word

abbrev Color := Bits (Fin 4)
def low (v : Color) := v 0

variable {S J : Type}

def x (p : Triple S) := p.1
def y (p : Triple S) := p.2.1
def z (p : Triple S) := p.2.2
def yz (p : Triple S) := (y p, z p)
def xz (p : Triple S) := (x p, z p)
def xy (p : Triple S) := (x p, y p)

/-- The color sum is zero at every position. -/
def Colored (u : J → Triple S) (c : S → Color) :=
  ∀ i, c (x (u i)) + c (y (u i)) = c (z (u i))

/-- The three pairs of shared symbol strings come from three words.
Their assembly must again have the prescribed type. -/
def Rigid (u : J → Triple S) :=
  ∀ i j k : Word u, Agree (map x) (map y) (map z) i j k →
    ∃ w : Word u, map x w = map x i ∧ map y w = map y i ∧ map z w = map z j

variable {u : J → Triple S} {c : S → Color}

lemma Colored.word (h : Colored u c) (w : Word u) : Colored w.val c := by
  obtain ⟨e, rfl⟩ := exists_arrange w
  exact fun i => h (e i)

lemma pair_eq {T A B : Type} {u : J → T} (f : T → A) (g : T → B) {v w : Word u}
    (a : map f v = map f w) (b : map g v = map g w) :
    map (fun p => (f p, g p)) v = map (fun p => (f p, g p)) w :=
  Word.ext <| funext fun i => Prod.ext (congrFun (congrArg val a) i) (congrFun (congrArg val b) i)

lemma axes_ext {v w : Word u} (a : map x v = map x w) (b : map y v = map y w)
    (d : map z v = map z w) : v = w :=
  Word.ext (congrArg val (pair_eq x yz a (pair_eq y z b d)))

lemma Rigid.indep (h : Rigid u) {T : Finset (Word u)}
    (hx : Isolated (map x) (map yz) T) (hy : Isolated (map y) (map xz) T)
    (hz : Isolated (map z) (map xy) T)
    {i j k : Word u} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
    (a : Agree (map x) (map y) (map z) i j k) : i = j ∧ i = k := by
  obtain ⟨w, p, q, r⟩ := h i j k a
  have h₁ := hz i hi j hj w (pair_eq x y p q) r
  have h₂ := hy j hj i hi w (pair_eq x z (p.trans a.1) r) q
  have h₃ := hx k hk i hi w (pair_eq y z (q.trans a.2.1) (r.trans a.2.2)) p
  exact ⟨axes_ext a.1 h₂.symm h₁, axes_ext h₃.symm a.2.1 (h₁.trans a.2.2)⟩

variable [Fintype J]

/-- The complementary pair of symbols determines the color on this
axis, and the pair together with this symbol determines the row. -/
structure Axis (u : J → Triple S) (c : S → Color)
    (s : Triple S → S) (p : Triple S → S × S) : Prop where
  color : ∀ i j, p (u i) = p (u j) → c (s (u i)) = c (s (u j))
  sep : ∀ a b, p a = p b → s a = s b → a = b

omit [Fintype J] in
lemma Colored.axes (h : Colored u c) : Axis u c x yz ∧ Axis u c y xz ∧ Axis u c z xy := by
  refine ⟨⟨?_, fun _ _ hp hs => Prod.ext hs hp⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j hp
    obtain ⟨hy, hz⟩ := Prod.mk.inj hp
    apply add_right_cancel (b := c (y (u i)))
    rw [h, hy, h, hz]
  · intro i j hp
    obtain ⟨hx, hz⟩ := Prod.mk.inj hp
    apply add_left_cancel (a := c (x (u i)))
    rw [h, hx, h, hz]
  · intro a b hp hs
    exact Prod.ext (Prod.mk.inj hp).1 (Prod.ext hs (Prod.mk.inj hp).2)
  · intro i j hp
    obtain ⟨hx, hy⟩ := Prod.mk.inj hp
    rw [← h, ← h, hx, hy]
  · intro a b hp hs
    exact Prod.ext (Prod.mk.inj hp).1 (Prod.ext (Prod.mk.inj hp).2 hs)

namespace Axis
variable {s : Triple S → S} {p : Triple S → S × S}

/-- The length of the second index in the thinning argument. -/
abbrev Record (u : J → Triple S) (c : S → Color) (s : Triple S → S) (p : Triple S → S × S) :=
  Fin (fan (s ∘ u) c / fan u p + 1)

lemma le (h : Axis u c s p) : fan u p ≤ fan (s ∘ u) c := by
  let A := {w : Word u // map p w = arrange (p ∘ u) 1}
  let B := {v : Word (s ∘ u) // map c v = arrange (c ∘ s ∘ u) 1}
  have hp (w : A) : p ∘ w.val.val = p ∘ u := congrArg Word.val w.property
  have hB (w : A) : map c (map s w.val) = arrange (c ∘ s ∘ u) 1 := by
    apply Word.ext
    obtain ⟨v, hv⟩ := w.val.order
    have eq := hp w
    rw [← hv] at eq
    change c ∘ s ∘ w.val.val = c ∘ s ∘ u
    rw [← hv]
    exact funext fun j => h.color (v j) j (congrFun eq j)
  apply Fintype.card_le_of_injective (fun w : A => (⟨map s w.val, hB w⟩ : B))
  intro v w he
  have hs : s ∘ v.val.val = s ∘ w.val.val := congrArg (fun b : B => b.val.val) he
  exact Subtype.ext (Word.ext (funext fun j =>
    h.sep _ _ (congrFun ((hp v).trans (hp w).symm) j) (congrFun hs j)))

lemma cost (h : Axis u c s p) :
    size (Record u c s p) ≤ log 2 + size (Word (s ∘ u)) - size (Word (c ∘ s ∘ u)) -
      log (fan u p) := by
  have r := fan_pos u p
  have t := fan_pos (s ∘ u) c
  have hc : (fan (s ∘ u) c / fan u p + 1) * fan u p ≤ 2 * fan (s ∘ u) c := by
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) h.le
  have hh := log_le_log (by positivity : (0 : ℝ) < ↑((fan (s ∘ u) c / fan u p + 1) * fan u p))
    (Nat.cast_le.mpr hc)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_fan (s ∘ u) c] at hh
  rw [size, card_fin]
  change _ ≤ _ + _ - size (Word (c ∘ (s ∘ u))) - _
  linarith

/-- Properties passed to every subsequent restriction of T. -/
structure Index (u : J → Triple S) (c : S → Color) (s : Triple S → S)
    (p : Triple S → S × S) (T : Finset (Word u)) where
  write : Word u → Record u c s p
  isolated : Isolated (map s) (map p) T
  read : Reads (map s) (map c ∘ map s) write T

def Index.restrict {T V : Finset (Word u)} (r : Index u c s p T) (h : V ⊆ T) :
    Index u c s p V where
  write := r.write
  isolated i hi j hj := r.isolated i (h hi) j (h hj)
  read i hi j hj := r.read i (h hi) j (h hj)

lemma select (u : J → Triple S) (c : S → Color) (s : Triple S → S) (p : Triple S → S × S)
    (V : Finset (Word u)) :
    ∃ T ⊆ V, V.card ≤ 8 * fan u p * T.card ∧ Nonempty (Index u c s p T) := by
  obtain ⟨T, ht, r, hs, hi, hr⟩ := thin (map s) (map p) (map c) V
    (fan_pos u p) (fun i => (card_fiber p (map p i)).le)
    (N := fan (s ∘ u) c) (fun v => (card_fiber c (map c v)).le)
  exact ⟨T, ht, hs, ⟨r, hi, hr⟩⟩

end Axis

/-- Rank a word within a fiber of its letterwise projection. -/
def rank {T U : Type} {u : J → T} (g : T → U) (v : Word u) : Fin (fan u g) :=
  (equivOfCardEq ((card_fiber g (map g v)).trans (card_fin _).symm)) ⟨v, rfl⟩

lemma rank_inj {T U : Type} {u : J → T} {g : T → U} {v w : Word u}
    (h : map g v = map g w) (hr : rank g v = rank g w) : v = w := by
  let e (a : Word (g ∘ u)) := equivOfCardEq ((card_fiber g a).trans (card_fin _).symm)
  have eq : e (map g v) ⟨v, rfl⟩ = e (map g w) ⟨w, rfl⟩ := hr
  rw [show e (map g v) ⟨v, rfl⟩ = e (map g w) ⟨v, h⟩ by
    generalize map g w = a at h ⊢
    subst a
    rfl] at eq
  exact congrArg Subtype.val ((e _).injective eq)

end F2Corners
