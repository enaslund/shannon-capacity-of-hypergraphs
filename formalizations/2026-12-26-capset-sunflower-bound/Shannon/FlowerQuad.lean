module

public import Shannon.FlowerSupport
public import Shannon.AdmValK

@[expose] public section

/-!
# Four-letter prices for the signed products

The first bit of a refinement interchanges two corners. The next two
bits select one of the three inequalities. The remaining 12-bit words
give gate choices and, for the three-position refinement, the indices
of the binary contacts used to pay for it.
-/

namespace Shannon.Flower.Wide
open Tensor Target AdmVal

namespace Book
variable (b : Book)

def base : Ops Quote where
  plus := (· + ·)
  sun := b.sun
  tri := b.tri
  quad := fun _ _ _ _ _ => .idle
  zero := .idle
  one := 1
  six := 6
  ten := 10
  sixth := .ratio 1 6
  mul := (· * ·)

def refineK (mode : ℕ) (g : ℕ → ℕ) (a c d e : Quote) :=
  if mode = 0 then b.sun (g 0) e (a+c)
  else if mode = 1 then b.tri (g 1) a (b.sun (g 0) d c) e
  else b28 b.base g a c d e
    (b.point (b.tx (g 5))) (b.point (b.ty (g 5)))
    (b.point (b.tx (g 6))) (b.point (b.ty (g 6)))
    (b.point (b.tx (g 7))) (b.point (b.ty (g 7)))

def quad (i : ℕ) (a c d e : Quote) :=
  let k := word 128 b.quads i
  let f := b.refineK ((k/2)%4) (word 12 (k/8))
  if k%2 = 0 then f a c d e else f c a d e

def ops : Ops Quote := { b.base with quad := b.quad }

end Book

namespace Panel

variable {b : Book} (M : Panel b)

lemma six : M.L 6 6 := by
  change Quote.Valid M.delta (Quote.ratio 6 1) 6
  simpa only [Nat.cast_ofNat] using (Quote.Valid.num (x := M.delta) 6)

lemma ten : M.L 10 10 := by
  change Quote.Valid M.delta (Quote.ratio 10 1) 10
  simpa only [Nat.cast_ofNat] using (Quote.Valid.num (x := M.delta) 10)

lemma sixth : M.L (.ratio 1 6) (1/6) := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using
    (Quote.Valid.ratio (x := M.delta) (m := 1) (by decide : 0 < 6))

lemma base : Sound M.V b.base M.L where
  nonneg := Quote.Valid.nonneg
  zero := le_rfl
  one := Quote.Valid.one
  six := M.six
  ten := M.ten
  sixth := M.sixth
  plus := M.plus
  mul := M.times
  sun := M.sun
  tri := M.tri
  quad := fun _ _ _ _ _ => Adm.evenModel.nonneg M.V _

variable {a c d e : Quote} {u v w t : ℝ}

lemma refineK (mode : ℕ) (g : ℕ → ℕ) (ha : M.L a u) (hc : M.L c v)
    (hd : M.L d w) (he : M.L e t) :
    M.L (b.refineK mode g a c d e) (Adm.K M.V u v w t) := by
  have h := K_lower M.V ha.nonneg hc.nonneg hd.nonneg he.nonneg
  unfold Book.refineK
  split
  · exact (M.sun _ he (M.plus ha hc)).mono h.1
  split
  · exact (M.tri _ ha (M.sun _ hd hc) he).mono h.2
  obtain ⟨z,hz,hl⟩ := M.base.b28 g ha hc hd he (M.x (g 5)) (M.y (g 5))
    (M.x (g 6)) (M.y (g 6)) (M.x (g 7)) (M.y (g 7))
    (M.t (g 5)).unit (M.t (g 6)).unit (M.t (g 7)).unit
  exact hl.mono hz

lemma quad (i : ℕ) (ha : M.L a u) (hc : M.L c v) (hd : M.L d w) (he : M.L e t) :
    M.L (b.quad i a c d e) (Adm.K M.V u v w t) := by
  unfold Book.quad
  dsimp only
  split
  · exact M.refineK _ _ ha hc hd he
  rw [Adm.K_swap]
  exact M.refineK _ _ hc ha hd he

lemma sound : Sound M.V b.ops M.L := { M.base with quad := M.quad }

end Panel
end Shannon.Flower.Wide
