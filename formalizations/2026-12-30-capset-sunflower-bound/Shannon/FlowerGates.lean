module

public import Shannon.FlowerForms
public import Shannon.AdmValCost

@[expose] public section

/-!
# Lower prices for the finite gates

Binary selectors can use either single letter or a supporting form.
For the signed and shell alphabets we always use a supporting form.
-/

namespace Shannon.Flower.Wide
open Tensor Target

noncomputable section

def House {T : Graph} (V : Global T) (a b c d : ℝ) :=
  Schedule.shell.price V ![a,b,c,d]

end

namespace Book
variable (b : Book)

def sun (k : ℕ) (a d : Quote) : Quote :=
  if k = 0 then a else if k = 1 then d else b.form .bin (2*(k-2)) ![a,d]

def tri (k : ℕ) (a d e : Quote) : Quote :=
  b.form .tri k ![a,d,e]

def house (k : ℕ) (a d e f : Quote) : Quote :=
  b.form .shell k ![a,d,e,f]

end Book

namespace Panel
variable {b : Book} (M : Panel b)
  {a d e f : Quote} {x y z w : ℝ}

lemma zero : M.L .idle 0 := le_rfl (a := (0:ℝ))
lemma one : M.L 1 1 := Quote.Valid.one
lemma two : M.L 2 2 := by
  change Quote.Valid M.delta (Quote.ratio 2 1) 2
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 2
lemma three : M.L 3 3 := by
  change Quote.Valid M.delta (Quote.ratio 3 1) 3
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 3
lemma four : M.L 4 4 := by
  change Quote.Valid M.delta (Quote.ratio 4 1) 4
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 4
lemma five : M.L 5 5 := by
  change Quote.Valid M.delta (Quote.ratio 5 1) 5
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 5
lemma six : M.L 6 6 := by
  change Quote.Valid M.delta (Quote.ratio 6 1) 6
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 6
lemma ten : M.L 10 10 := by
  change Quote.Valid M.delta (Quote.ratio 10 1) 10
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 10

lemma plus (ha : M.L a x) (hd : M.L d y) : M.L (a+d) (x+y) := ha.add hd
lemma mul (ha : M.L a x) (hd : M.L d y) : M.L (a*d) (x*y) := ha.mul hd

lemma sun (k : ℕ) (ha : M.L a x) (hd : M.L d y) :
    M.L (b.sun k a d) (S M.V x y) := by
  unfold Book.sun
  split
  · exact ha.mono (ordered.lower M.V ![x,y] 0)
  split
  · exact hd.mono (ordered.lower M.V ![x,y] 1)
  refine M.form .bin _ (u := ![x,y]) ?_
  change ∀ i : Fin 2, M.L (![a,d] i) (![x,y] i)
  intro i
  fin_cases i <;> assumption

lemma tri (k : ℕ) (ha : M.L a x) (hd : M.L d y) (he : M.L e z) :
    M.L (b.tri k a d e) (A M.V x y z) := by
  refine M.form .tri k (u := ![x,y,z]) ?_
  change ∀ i : Fin 3, M.L (![a,d,e] i) (![x,y,z] i)
  intro i
  fin_cases i <;> assumption

lemma house (k : ℕ) (ha : M.L a x) (hd : M.L d y) (he : M.L e z) (hf : M.L f w) :
    M.L (b.house k a d e f) (House M.V x y z w) := by
  refine M.form .shell k (u := ![x,y,z,w]) ?_
  change ∀ i : Fin 4, M.L (![a,d,e,f] i) (![x,y,z,w] i)
  intro i
  fin_cases i <;> assumption

end Panel
end Shannon.Flower.Wide
