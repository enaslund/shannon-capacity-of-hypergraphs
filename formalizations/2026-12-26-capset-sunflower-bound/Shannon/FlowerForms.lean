module

public import Shannon.FlowerPanel

@[expose] public section

/-!
# Supporting forms at contacts

The selector of a form is twice the contact index plus its exchange
bit. For comparisons between two contacts we may independently
choose the proportions for averaging the logarithms. The four
choices use the ordinary sum, either law, and the mean of the laws.
-/

namespace Shannon.Flower.Wide
open Tensor Target

def side (c : ℕ) : Bool := c%2 == 1

namespace Book
variable (b : Book)

def form (g : Kind) (c : ℕ) (z : g.Index → Quote) : Quote :=
  collect (· + ·) g.last fun j => b.coeff (c/2) g (g.order (side c) j) * z j

def selected (i : ℕ) (g : Kind) (c mode : ℕ) (j : g.Index) : ℕ :=
  let a := b.mass i g j
  let d := b.mass (c/2) g (g.order (side c) j)
  if mode = 1 then a else if mode = 2 then d
  else a*b.total (c/2) g + d*b.total i g

def blend (a d : ℕ × Quote) := (a.1+d.1,Quote.blend a.1 d.1 a.2 d.2)

def compare (i : ℕ) (g : Kind) (c mode : ℕ) : Quote :=
  if mode = 0 then b.form g c (b.atPoint i g)
  else
    (collect blend g.last fun j =>
      (b.selected i g c mode j,b.coeff (c/2) g (g.order (side c) j) * b.atPoint i g j)).2

def complete (i : ℕ) := b.form .tri (2*i) ![.idle,1,1]

end Book

namespace Panel
variable {b : Book} (M : Panel b)

lemma form (g : Kind) (c : ℕ) {a : g.Index → Quote} {u : g.Index → ℝ}
    (h : ∀ j, M.L (a j) (u j)) : M.L (b.form g c a) (g.model.price M.V u) := by
  have e := Kind.contact_order (M.law (c/2) g) (side c)
  have d := e.support u (fun i => (h i).nonneg)
  refine Quote.Valid.mono ?_ d
  refine collect_sum (L := M.L) (fun x y => x.add y M.bounded) ?_
  intro j
  simpa only [Function.comp_apply,div_mul_eq_mul_div] using
    (M.coeff (c/2) g (g.order (side c) j)).mul (h j)

lemma compare (i : ℕ) (g : Kind) (c mode : ℕ) :
    M.L (b.compare i g c mode) 1 := by
  unfold Book.compare
  split
  · exact (M.form g c (M.point i g)).mono (M.law i g).unit.le
  have e := Kind.contact_order (M.law (c/2) g) (side c)
  have d := e.support (M.x i g) (fun j => (M.xp i g j).le)
  refine Quote.Valid.mono ?_ (d.trans_eq (M.law i g).unit)
  refine collect_sum (op := Book.blend) (L := fun p v => M.L p.2 v)
    (fun {_ _ _ _} h k => Quote.Valid.blend M.bounded _ _ h k) ?_
  intro j
  simpa only [Function.comp_apply,div_mul_eq_mul_div] using
    (M.coeff (c/2) g (g.order (side c) j)).mul (M.point i g j)

lemma coeff_le (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.coeff i g j) 1 :=
  (M.coeff i g j).mono (div_le_one_of_le₀ ((M.law _ _).le j) (M.xp _ _ j).le)

lemma point_le (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.atPoint i g j) 1 :=
  (M.point i g j).mono (M.xu _ _ j)

private lemma opposite {T : Graph} (V : Global T) : A V 0 1 1 ≤ 1 := by
  conv_rhs => rw [← Binary.atom_price V 1 zero_lt_one]
  refine signed.of_active V _ (fun _ => ()) ?_ ?_
  · have hn (i : {i // (0 : ℝ) < ![0,1,1] i}) : i.val ≠ 0 := by
      intro e
      have j := i.property
      rw [e] at j
      exact lt_irrefl _ j
    exact fun i j k _ => .inr (.inl ⟨hn i,hn j,hn k⟩)
  · rintro ⟨i,h⟩
    fin_cases i
    · exact (lt_irrefl _ h).elim
    · rfl
    · rfl

lemma complete (i : ℕ) : M.L (b.complete i) 1 := by
  refine Quote.Valid.mono (M.form .tri (2*i) (u := ![0,1,1]) ?_) (opposite M.V)
  change ∀ j : Fin 3, M.L (![.idle,1,1] j) (![0,1,1] j)
  intro j
  fin_cases j
  · exact (le_refl (0:ℝ))
  · exact Quote.Valid.one
  · exact Quote.Valid.one

end Panel
end Shannon.Flower.Wide
