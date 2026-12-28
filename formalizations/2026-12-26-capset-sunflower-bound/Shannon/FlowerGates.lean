module

public import Shannon.FlowerForms
public import Shannon.AdmValCost

@[expose] public section

/-!
# Lower prices for the finite gates

A selector may call a supporting form directly or first read the
letters through a smaller quotient. The finite checks here verify
the latter alternatives for arbitrary nonnegative weights.
-/

namespace Shannon.Flower.Wide
open Tensor Target

noncomputable section

def House {T : Graph} (V : Global T) (a b c d : ℝ) :=
  Schedule.shell.price V ![a,b,c,d]

section
open Region Adm.Partition
variable {T : Graph} (V : Global T) {a b c d : ℝ}

local instance binReading (i j k : Fin 2) : Decidable (S2 i j k) := by
  unfold S2
  infer_instance

private lemma signed_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    S V b a ≤ A V a b c ∧ S V c a ≤ A V a b c := by
  have hv : Nonneg ![a,b,c] := by intro i; fin_cases i <;> assumption
  have cost := AdmVal.Budget.model V signed hv
  have pr : Projects (ground signed ![a,b,c]) (Ak 2) id := fun _ _ _ h => h
  have pt := singleton V signed hv
  exact ⟨cost.bound (sun_cover pr (by decide) (pt 1) (pt 0)),
    cost.bound (sun_cover pr (by decide) (pt 2) (pt 0))⟩

private lemma corner_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    S V d (a+b) ≤ Adm.K V a b c d ∧ A V a (S V c b) d ≤ Adm.K V a b c d ∧
    A V b (S V c a) d ≤ Adm.K V a b c d ∧ S V (A V a c d) b ≤ Adm.K V a b c d := by
  have hv : Nonneg ![a,b,c,d] := by intro i; fin_cases i <;> assumption
  have cost := AdmVal.Budget.model V Adm.evenModel hv
  have pr : Projects (ground Adm.evenModel ![a,b,c,d]) Adm.evenRel id := fun _ _ _ h => h
  have pt := singleton V Adm.evenModel hv
  exact ⟨cost.bound (sun_cover pr (by decide) (pt 3)
      (plus_cover pr (by decide) (pt 0) (pt 1))),
    cost.bound (tri_cover pr (by decide) (pt 0)
      (sun_cover pr (by decide) (pt 2) (pt 1)) (pt 3)),
    cost.bound (tri_cover pr (by decide) (pt 1)
      (sun_cover pr (by decide) (pt 2) (pt 0)) (pt 3)),
    cost.bound (sun_cover pr (by decide)
      (tri_cover pr (by decide) (pt 0) (pt 2) (pt 3)) (pt 1))⟩

local instance shellReading (i j k : Fin 4) : Decidable (Seeds.H i j k) := by
  unfold Seeds.H
  infer_instance

lemma house_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    A V a (S V b c) d ≤ House V a b c d := by
  have hv : Nonneg ![a,b,c,d] := by intro i; fin_cases i <;> assumption
  have cost := AdmVal.Budget.model V Schedule.shell hv
  have pr : Projects (ground Schedule.shell ![a,b,c,d]) Seeds.H id := fun _ _ _ h => h
  have pt := singleton V Schedule.shell hv
  exact cost.bound (tri_cover pr (by decide +kernel) (pt 0)
    (sun_cover pr (by decide +kernel) (pt 1) (pt 2)) (pt 3))

end
end

namespace Book
variable (b : Book)

def sun (k : ℕ) (a d : Quote) : Quote :=
  if k = 0 then a else if k = 1 then d else b.form .bin (2*(k-2)) ![a,d]

def tri (k : ℕ) (a d e : Quote) : Quote :=
  if k < 1024 then b.form .tri k ![a,d,e]
  else if k < 1536 then b.sun (k%512) d a else b.sun (k%512) e a

def corner (k : ℕ) (a d e f : Quote) : Quote :=
  if k < 1024 then b.form .corner k ![a,d,e,f]
  else
    let s := k%512
    let t := k/8192
    match k/2048%4 with
    | 0 => b.sun s f (a+d)
    | 1 => b.tri t a (b.sun s e d) f
    | 2 => b.tri t d (b.sun s e a) f
    | _ => b.sun s (b.tri t a e f) d

def house (k : ℕ) (a d e f : Quote) : Quote :=
  if k < 1024 then b.form .shell k ![a,d,e,f]
  else b.tri (k/2048) a (b.sun (k%512) d e) f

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

lemma plus (ha : M.L a x) (hd : M.L d y) : M.L (a+d) (x+y) := ha.add hd M.bounded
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
  unfold Book.tri
  split
  · refine M.form .tri _ (u := ![x,y,z]) ?_
    change ∀ i : Fin 3, M.L (![a,d,e] i) (![x,y,z] i)
    intro i
    fin_cases i <;> assumption
  have h := signed_lower M.V ha.nonneg hd.nonneg he.nonneg
  split
  · exact (M.sun (k%512) hd ha).mono h.1
  · exact (M.sun (k%512) he ha).mono h.2

lemma corner (k : ℕ) (ha : M.L a x) (hd : M.L d y) (he : M.L e z) (hf : M.L f w) :
    M.L (b.corner k a d e f) (Adm.K M.V x y z w) := by
  unfold Book.corner
  split
  · refine M.form .corner _ (u := ![x,y,z,w]) ?_
    change ∀ i : Fin 4, M.L (![a,d,e,f] i) (![x,y,z,w] i)
    intro i
    fin_cases i <;> assumption
  have h := corner_lower M.V ha.nonneg hd.nonneg he.nonneg hf.nonneg
  dsimp only
  split
  · exact (M.sun _ hf (M.plus ha hd)).mono h.1
  · exact (M.tri _ ha (M.sun _ he hd) hf).mono h.2.1
  · exact (M.tri _ hd (M.sun _ he ha) hf).mono h.2.2.1
  · exact (M.sun _ (M.tri _ ha he hf) hd).mono h.2.2.2

lemma house (k : ℕ) (ha : M.L a x) (hd : M.L d y) (he : M.L e z) (hf : M.L f w) :
    M.L (b.house k a d e f) (House M.V x y z w) := by
  unfold Book.house
  split
  · refine M.form .shell _ (u := ![x,y,z,w]) ?_
    change ∀ i : Fin 4, M.L (![a,d,e,f] i) (![x,y,z,w] i)
    intro i
    fin_cases i <;> assumption
  exact (M.tri _ ha (M.sun _ hd he) hf).mono
    (house_lower M.V ha.nonneg hd.nonneg he.nonneg hf.nonneg)

end Panel
end Shannon.Flower.Wide
