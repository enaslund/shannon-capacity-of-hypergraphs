module

public import F5Four.Local
public import F5Four.Cover

/-! # The 37-coordinate block and its two inputs -/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset

abbrev Y := Fin 7 → Plane
abbrev Tags := Site → F

def extendY : Y →+ (Site → Plane) := AddMonoidHom.mk'
  (fun y i => Fin.cons (α := fun _ => Plane) (-∑ j, y j) y i) (by
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [Pi.add_apply, Fin.cons_zero, Fin.cons_succ, sum_add_distrib, neg_add])

lemma sumY (y : Y) : ∑ i, extendY y i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [extendY]

lemma extendY_inj : Function.Injective extendY := by
  intro a b e
  funext i
  simpa [extendY] using congrFun e i.succ

def twist (e : Tags) (a : F) := a * ∏ i, chi (e i) a

lemma chi_sq : ∀ t a, chi t a ^ 2 = 1 := by decide
lemma phase_sq : ∀ m, phase m ^ 2 = 1 := by decide

lemma chi_congr (t : F) {a b : F} (h : a^2 = b^2) : chi t a = chi t b := by
  simp only [chi, h]

lemma twist_sq (e : Tags) (a : F) : twist e a ^ 2 = a^2 := by
  simp [twist, mul_pow, ← prod_pow, chi_sq]

lemma twist_twice (e : Tags) (a : F) : twist e (twist e a) = a := by
  rw [twist, show (∏ i, chi (e i) (twist e a)) = ∏ i, chi (e i) a from
    prod_congr rfl fun i _ => chi_congr _ (twist_sq _ _)]
  simp [twist, mul_assoc, ← sq, ← prod_pow, chi_sq]

lemma twist_inj (e : Tags) : Function.Injective (twist e) :=
  Function.Involutive.injective (twist_twice e)

def stamp (t a : F) (m : Mode) := a * phase m * chi t a * chi (t+a) a

lemma stamp_sq (t a : F) (m : Mode) : stamp t a m ^ 2 = a^2 := by
  simp [stamp, mul_pow, chi_sq, phase_sq]

abbrev Block := Tags × F × Y × X

namespace Block

abbrev e (z : Block) := z.1
abbrev b (z : Block) := z.2.1
abbrev y (z : Block) := z.2.2.1
abbrev x (z : Block) := z.2.2.2

def key (z : Block) := twist z.e z.b

def u (z : Block) : Bool := decide (z.key^2 = 1)
def v (z : Block) : Bool := decide (z.key = 1 ∨ z.key = 2)

def last (z : Block) : Tags :=
  fun i => tag (extendX z.x i) (extendY z.y i) (z.e i)

/-- Fifteen cubic variables, fourteen quadratic variables and eight outputs. -/
def word (z : Block) : Word 37 :=
  Fin.append (concat (fun w : K => ![w.1, w.2.1, w.2.2]) z.x)
    (Fin.append (concat (fun w : Plane => ![w.1, w.2]) z.y) z.last)

end Block

variable {a b c d : Block}

structure Frame (a b c d : Block) : Prop where
  lx : Line a.x b.x c.x d.x
  ly : Line a.y b.y c.y d.y
  lz : Line a.last b.last c.last d.last

private lemma project {n m : ℕ} {x y z w : Word n} {u v s t : Word m}
    (l : Line (Fin.append x u) (Fin.append y v) (Fin.append z s) (Fin.append w t)) :
    Line x y z w ∧ Line u v s t :=
  ⟨.of_apply fun i => by simpa only [Fin.append_left] using l.apply (Fin.castAdd m i),
   .of_apply fun i => by simpa only [Fin.append_right] using l.apply (Fin.natAdd n i)⟩

lemma frame (l : Line a.word b.word c.word d.word) : Frame a b c d := by
  unfold Block.word at l
  obtain ⟨x, r⟩ := project l
  obtain ⟨y, z⟩ := project r
  refine ⟨.of_apply fun i => ?_, .of_apply fun j => ?_, z⟩
  · have g := x.read i
    exact ⟨Prod.ext (g.apply 0).1 (Prod.ext (g.apply 1).1 (g.apply 2).1),
      Prod.ext (g.apply 0).2 (Prod.ext (g.apply 1).2 (g.apply 2).2)⟩
  · have g := y.read j
    exact ⟨Prod.ext (g.apply 0).1 (g.apply 1).1, Prod.ext (g.apply 0).2 (g.apply 1).2⟩

lemma Frame.cubic (l : Frame a b c d) (i : Site) :
    C (extendX (b.x - a.x) i) + third (a.e i) (b.e i) (c.e i) (d.e i) = 0 := by
  rw [map_sub]
  exact step_cubic ((l.lx.map extendX).apply i) ((l.ly.map extendY).apply i) (l.lz.apply i)

lemma Frame.odd (l : Frame a b c d) (h : b.x - a.x = 0) (i : Site) :
    third (a.e i) (b.e i) (c.e i) (d.e i) = 0 := by
  simpa only [h, map_zero, Pi.zero_apply, (C_zero 0).mpr rfl, zero_add] using l.cubic i

lemma Frame.even (l : Frame a b c d) (h : b.x - a.x = 0) (i : Site) :
    dist (extendY b.y i - extendY a.y i) = -2 * gap (a.e i) (b.e i) (c.e i) (d.e i) := by
  have z := l.lz.apply i
  obtain ⟨f, g, k⟩ := l.lx.const h
  simp only [Block.last, ← f, ← g, ← k] at z
  have q := step_quadratic ((l.ly.map extendY).apply i) z
  rw [dist]
  change 4 * Q (extendY b.y i - extendY a.y i) + _ = 0 at q
  rw [add_eq_zero_iff_eq_neg] at q
  rw [neg_mul, ← mul_neg, ← q, ← mul_assoc, show (2 : F)*4=3 by decide]

private lemma Frame.eq (l : Frame a b c d) (e : a.e = b.e ∧ a.e = c.e ∧ a.e = d.e)
    (k : a.key = b.key ∧ a.key = c.key ∧ a.key = d.key) :
    a = b ∧ a = c ∧ a = d := by
  unfold Block.key at k
  have z := l.lz
  unfold Block.last at z
  simp only [← e.1, ← e.2.1, ← e.2.2] at z k
  have t (i : Site) := site_const ((l.lx.map extendX).apply i) ((l.ly.map extendY).apply i)
    (a := a.e i) (z.apply i)
  have fx := extendX_inj (funext fun i => (t i).1)
  have fy := extendY_inj (funext fun i => (t i).2)
  have x := l.lx.const (sub_eq_zero.mpr fx.symm)
  have y := l.ly.const (sub_eq_zero.mpr fy.symm)
  exact ⟨Prod.ext e.1 (Prod.ext (twist_inj _ k.1) (Prod.ext y.1 x.1)),
    Prod.ext e.2.1 (Prod.ext (twist_inj _ k.2.1) (Prod.ext y.2.1 x.2.1)),
    Prod.ext e.2.2 (Prod.ext (twist_inj _ k.2.2) (Prod.ext y.2.2 x.2.2))⟩

def Ordered (a b c d : Block) : Prop :=
  Aligned a.key b.key c.key d.key (a.e = b.e ∧ a.e = c.e ∧ a.e = d.e)

lemma Frame.recovers (l : Frame a b c d) (h : Ordered a b c d)
    (ha : a.key ≠ 0) (hb : b.key ≠ 0) : Recovers Block.u Block.v a b c d := by
  have f : ∀ u v : F, u ≠ 0 → v ≠ 0 → decide (u^2 = 1) = decide (v^2 = 1) → u^2 = v^2 :=
    by decide +kernel
  have g : ∀ u v : F, u^2 = v^2 → decide (u = 1 ∨ u = 2) = decide (v = 1 ∨ v = 2) → u = v :=
    by decide +kernel
  obtain ⟨ac, bd, t⟩ := h
  refine ⟨by simp only [Block.u, ac], by simp only [Block.u, bd], fun hu => ?_⟩
  have s := f _ _ ha hb hu
  obtain ⟨ac', bd', r⟩ := t s
  refine ⟨by simp only [Block.v, ac'], by simp only [Block.v, bd'], fun hv => ?_⟩
  have k := g _ _ s hv
  exact l.eq (r k) ⟨k, ac', k.trans bd'⟩

end Shannon.Four
