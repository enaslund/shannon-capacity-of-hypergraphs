module

public import Shannon.Outside

@[expose] public section

/-!
# A split of the 84 types in binary dimension three

A type consists of two unordered ordinary signatures and one exceptional
signature. These form a basis. In a proper triple the ordinary pairs share
one signature and the other three signatures occur in cyclic order.

Of the 84 types, 27 form the singleton side of an ordered split. In the
other side there are 45 isolated types and four disjoint triples. Give
the three members of each triple different colors.
-/

namespace Shannon.Layer.Active.Orbit
open Flags
open scoped BigOperators

abbrev B := F × F × F

inductive Shade
  | single
  | isolated
  | line (c : Fin 3)
  deriving DecidableEq
open Shade

def number (v : B) := v.1.val + 2 * v.2.1.val + 4 * v.2.2.val

/-- The units digit is the exceptional signature. -/
def shade (a b c : B) : Shade :=
  let i := number a
  let j := number b
  match 100 * min i j + 10 * max i j + number c with
  | 134 | 135 | 136 | 137 | 142 | 152 | 162 | 172 | 234
  | 237 | 251 | 254 | 261 | 267 | 342 | 372 | 452 | 461
  | 463 | 465 | 467 | 472 | 571 | 573 | 574 | 576 | 672 => single
  | 124 | 127 | 235 | 236 => line 0
  | 247 | 241 | 256 | 253 => line 1
  | 271 | 274 | 263 | 265 => line 2
  | _ => isolated

def basis (x y z : B) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + y ≠ z

instance (x y z : B) : Decidable (basis x y z) := by unfold basis; infer_instance

def allowed : Shade → Shade → Shade → Bool
  | single, y, z => y != single && z != single
  | x, single, z => x != single && z != single
  | x, y, single => x != single && y != single
  | line i, line j, line k => i != j && j != k && k != i
  | _, _, _ => false

lemma swap (a b c : B) : shade a b c = shade b a c := by
  dsimp only [shade]
  rw [min_comm, max_comm]

lemma cycle : ∀ d a b c : B, basis d a b → basis d b c → basis d c a →
    allowed (shade d a b) (shade d b c) (shade d c a) := by decide +kernel

abbrev Frame := {v : B × B × B // basis v.1 v.2.1 v.2.2}
instance : Nonempty Frame := ⟨⟨((1, 0, 0), (0, 1, 0), (0, 0, 1)), by decide⟩⟩

def read (v : Frame) (f : B → F) : B := (f v.val.1, f v.val.2.1, f v.val.2.2)

def first (v : Frame) : B := read v Prod.fst
def second (v : Frame) : B := read v (fun x => x.2.1)
def third (v : Frame) : B := read v (fun x => x.2.2)

lemma transpose : ∀ v : Frame, basis (first v) (second v) (third v) := by decide +kernel

def tag (v : Frame) := shade (first v) (second v) (third v)

def onLine (x : Shade) : Prop := x ≠ single ∧ x ≠ isolated
instance (x : Shade) : Decidable (onLine x) := by unfold onLine; infer_instance

lemma counts :
    Fintype.card Frame = 168 ∧
    (Finset.univ.filter fun v => tag v = single).card = 54 ∧
    (Finset.univ.filter fun v => tag v = isolated).card = 90 ∧
    (Finset.univ.filter fun v => onLine (tag v)).card = 24 := by decide +kernel

lemma reverse : ∀ x y z : Shade, allowed x z y → allowed x y z := by
  rintro (_|_|i) (_|_|j) (_|_|k) <;>
    first | decide | simp [allowed, and_comm, and_left_comm, ne_comm]

lemma mapped (f : B ≃ₗ[F] B) {a b c : B} :
    basis (f a) (f b) (f c) ↔ basis a b c := by
  simp [basis, ← map_add]

/-- Changing coordinates permutes the ordered bases. -/
def changeBasis (f : B ≃ₗ[F] B) : Frame ≃ Frame where
  toFun v := ⟨(f v.val.1, f v.val.2.1, f v.val.2.2), (mapped f).mpr v.property⟩
  invFun v := ⟨(f.symm v.val.1, f.symm v.val.2.1, f.symm v.val.2.2),
    (mapped f.symm).mpr v.property⟩
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

end Shannon.Layer.Active.Orbit

/-!
## Coordinates for a flag with two available axes

Adjoin the two axes to the original upper and intersect with the
kernel of the cuts. This adds two dimensions to the surviving point.
On the resulting three-space, read off the two outside coordinates
and the exceptional coordinate. These three readings determine a
vector uniquely.
-/

noncomputable section
namespace Shannon.Layer.Active.Chart
open Tensor Flags Orbit
open scoped Classical

variable {E β : Type} [AddCommGroup E] [Module F E]
    {G : Model β} {L : β → Flag E} {s : Finset β} {K : Space E} {C : Chart E β}
    {i j k : β} {a b : C.I}

def hull (C : Chart E β) (K : Space E) (i : β) :=
  C.U i ⊔ (C.outside K i).sup fun a => F ∙ C.e a

lemma hull_pair (e : C.outside K i = {a, b}) :
    C.hull K i = adjoin (adjoin (C.U i) (C.e a)) (C.e b) := by
  simp [hull, e, Finset.sup_insert, adjoin, sup_assoc]

private lemma absent {U : Space E} (hb : b ∈ C.axes)
    (h : U ≤ (C.p b).ker) : C.e b ∉ U := by
  intro he
  have e : C.p b (C.e b) = 0 := h he
  simp [C.dual b hb b hb] at e

private lemma drop {U : Space E} {v : E} (hb : b ∈ C.axes)
    (h : U ≤ (C.p b).ker) (m : v ∈ adjoin U (C.e b)) (e : C.p b v = 0) : v ∈ U := by
  rcases cases_mem m with m | ⟨t, ht, rfl⟩
  · exact m
  have z : C.p b t = 0 := h ht
  simp [z, C.dual b hb b hb] at e

variable [Finite E]

/-- Fix a frame for each three-space. The choice must depend only on
the space, since we will use the same frame on three neighboring flags. -/
def sample (W : Space E) (u : B) : E :=
  if h : Module.finrank F W = Module.finrank F B then
    LinearEquiv.ofFinrankEq B W h.symm u
  else 0

def label (C : Chart E β) (K : Space E) (i : β) (r : Frame) (a : C.I) : B :=
  read r fun v => C.p a (sample (K ⊓ C.hull K i) v)

lemma Fits.frame (h : C.Fits G L s K) (f : System 0 G L s) (hi : i ∈ s)
    (ne : a ≠ b) (e : C.outside K i = {a, b}) :
    ∃ u : Frame ≃ Frame, ∀ r,
      (C.label K i r a, C.label K i r b, C.label K i r (C.tip i)) =
        (first (u r), second (u r), third (u r)) := by
  obtain ⟨ha, na, ma⟩ := Finset.mem_filter.mp
    (show a ∈ C.outside K i by rw [e]; simp)
  obtain ⟨hb, nb, mb⟩ := Finset.mem_filter.mp
    (show b ∈ C.outside K i by rw [e]; simp)
  have ha' := C.zero i a ha na
  have hb' : adjoin (C.U i) (C.e a) ≤ (C.p b).ker :=
    adjoin_le (C.zero i b hb nb) (by
      change C.p b (C.e a) = 0
      rw [C.dual _ hb _ ha, ite_eq_right ne.symm])
  let W := K ⊓ C.hull K i
  have dim : Module.finrank F W = Module.finrank F B := by
    have eq : K ⊔ C.hull K i = K ⊔ C.U i := by
      rw [hull_pair e]
      exact le_antisymm (sup_le le_sup_left (adjoin_le (adjoin_le le_sup_right ma) mb))
        (sup_le_sup_left ((le_adjoin _ _).trans (le_adjoin _ _)) K)
    have r := Submodule.finrank_sup_add_finrank_inf_eq K (C.hull K i)
    have q := Submodule.finrank_sup_add_finrank_inf_eq K (C.U i)
    change _ + Module.finrank F W = _ at r
    rw [eq, hull_pair e, Flags.rank (absent hb hb'), Flags.rank na] at r
    rw [← h.upper hi, (f.dims hi).2.2] at q
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    omega
  let p : W →ₗ[F] B := ((C.p a).prod ((C.p b).prod (C.p (C.tip i)))).domRestrict W
  have inj : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    change (C.p a v.val, C.p b v.val, C.p (C.tip i) v.val) = ((0, 0, 0) : B) at hv
    obtain ⟨x, y, z⟩ := Prod.mk.inj hv |>.imp_right Prod.mk.inj
    have m := v.property.2
    rw [hull_pair e] at m
    have e : v.val ∈ (L i).2 := by
      rw [h.upper hi]
      exact ⟨v.property.1, drop ha ha' (drop hb hb' m y) x⟩
    have t := (h.tip hi).2.2 (show v.val ∈ (L i).2 ⊓ (C.p (C.tip i)).ker from ⟨e, z⟩)
    rw [(f.dims hi).bottom] at t
    exact Subtype.ext t
  let u := (LinearEquiv.ofFinrankEq B W dim.symm).trans
    (LinearEquiv.ofInjectiveOfFinrankEq p inj dim)
  refine ⟨changeBasis u, fun r => ?_⟩
  unfold W at dim
  simp only [label, sample, dite_eq_left dim]
  rfl

end Shannon.Layer.Active.Chart
