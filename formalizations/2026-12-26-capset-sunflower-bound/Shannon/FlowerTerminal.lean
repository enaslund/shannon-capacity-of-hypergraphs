module

public import Shannon.FlowerOffer

@[expose] public section

/-!
# Endings of signed comparisons

A short ending appends a list of normalized binary positions, allowing
the two arms to be exchanged before each position. It then retains a
binary face. Powers use products of two or five identical signed inputs.
The code 104 joins one input with a fourth power at a paid position.
-/

namespace Shannon.Flower.Wide
open Tensor Target

structure End where
  mode : ℕ
  tags : ℕ
  last : ℕ
  tape : ℕ

namespace End

variable (f : End) (b : Book) (p : Offer)

def steps : ℕ → Offer
  | 0 => p
  | n+1 =>
    let i := word 12 f.tags n
    ((steps n).orient i).step b (i/2) (gates f.tape (2*n))

def short :=
  ((f.steps b p f.mode).orient f.last).face b (word 12 f.tape (2*f.mode))

def quote :=
  let g := gates f.tape
  let two := p.join p b (g 0)
  if f.mode = 100 then p.direct b f.tags g
  else if f.mode = 200 then two.direct b f.tags (gates f.tape 1)
  else if f.mode = 500 then
    let three := two.join p b (g 1)
    (three.join two b (g 2)).direct b f.tags (gates f.tape 3)
  else if f.mode = 104 then
    let four := two.join two b (g 1)
    (p.pair four b f.tags (gates f.tape 2)).finish b f.last (gates f.tape 7)
  else f.short b p

end End

namespace Panel

variable {b : Book} {M : Panel b} {p : Offer} {u : ℝ}

lemma Covers.steps (h : M.Covers p u) (f : End) (n : ℕ) :
    M.Covers (f.steps b p n) u := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih.orient _).step _ _

lemma Covers.short (h : M.Covers p u) (f : End) : M.L (f.short b p) u :=
  ((h.steps f _).orient _).face _

lemma Covers.quote (h : M.Covers p 1) (f : End) : M.L (f.quote b p) 1 := by
  have t := h.join_unit h (word 12 f.tape 0)
  unfold End.quote
  dsimp only
  split
  · exact h.direct _ _
  split
  · exact t.direct _ _
  split
  · exact ((t.join_unit h _).join_unit t _).direct _ _
  split
  · exact (h.pair (t.join_unit t _) _ _).finish _ _
  · exact h.short f

lemma signed_end {x y z : Quote} {a c d : ℝ} (f : End)
    (hx : M.L x a) (hy : M.L y c) (hz : M.L z d) :
    M.L (f.short b ⟨x,y,z,1⟩) (A M.V a c d) := by
  have h : M.Covers ⟨x,y,z,1⟩ (A M.V a c d) :=
    ⟨a,c,d,1,⟨hx,hy,hz,Quote.Valid.one⟩,(mul_one _).le⟩
  exact h.short f

end Panel
end Shannon.Flower.Wide
