module

public import Shannon.AdmValCost
public import Shannon.AdmCompatibility

@[expose] public section

/-!
# Signed powers and binary transfers

Rows of the product are numbered from zero with the binary coordinate
last. The ordered alphabet uses the doubled letter first. We charge
only the letters listed in each tree.
-/

namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition
open Adm.Partition.Tree

local instance transferOrdered (i j k : Fin 2) : Decidable (S2 i j k) := by unfold S2; infer_instance

variable {Ω : Graph} (V : Global Ω) {a b c d e f x y : ℝ}

private lemma signed (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Budget V (ground Target.signed ![a,b,c]) (A V a b c) :=
  Budget.model V Target.signed (by intro i; fin_cases i <;> assumption)

private lemma ordered (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Budget V (ground Target.ordered ![x,y]) (S V x y) :=
  Budget.model V Target.ordered (by intro i; fin_cases i <;> assumption)

private def sun := pair true 0
private def plus := pair false 0

private def aa (i : ℕ) := (Fin.ofNat 3 (i/3), Fin.ofNat 3 i)
private def asCell (i : ℕ) := (Fin.ofNat 2 i, Fin.ofNat 3 (i/2))
private def aas (i : ℕ) := (Fin.ofNat 2 i, aa (i/2))

private def direct := sun (leaf 2) (sun (plus (leaf 0) (leaf 5)) (leaf 1))
private def last := sun (sun (leaf 4) (plus (leaf 0) (leaf 3))) (leaf 1)
private def stepA :=
  tri 0 (leaf 1) (sun (leaf 4) (plus (leaf 0) (leaf 3))) (sun (leaf 2) (leaf 5))

private def sq := tri 0 (sun (plus (leaf 1) (leaf 6)) (leaf 0)) (leaf 4) (leaf 8)
private def paid :=
  tri 0
    (sun (plus (leaf 0) (leaf 3)) (leaf 1))
    (sun (leaf 14) (sun (plus (leaf 11) (leaf 12)) (leaf 13)))
    (sun (leaf 8) (plus (leaf 4) (sun (plus (leaf 6) (leaf 17)) (leaf 7))))

theorem Mprod (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    A V (S V (a*e+c*d) (a*d)) (b*e) (c*f) ≤ A V a b c * A V d e f := by
  have z := ((signed V ha hb hc).pair (signed V hd he hf)).tree aa
    (R := together (Ak 2) (Ak 2)) (fun _ _ _ h => h) (t := sq) (by decide +kernel)
  simp only [sq,sun,plus,Tree.run,exactPrices,↓reduceIte] at z
  norm_num [ground,cross,aa,Fin.ofNat] at z
  exact z

theorem DIRECT (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    S V (x*b) (S V (x*a+y*c) (y*a)) ≤ A V a b c * S V x y := by
  have z := ((ordered V hx hy).pair (signed V ha hb hc)).tree asCell
    (R := together S2 (Ak 2)) (fun _ _ _ h => h) (t := direct) (by decide +kernel)
  simp only [direct,sun,plus,Tree.run,exactPrices,↓reduceIte] at z
  norm_num [ground,cross,asCell,Fin.ofNat] at z
  rwa [mul_comm (A V a b c)]

theorem END (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    S V (S V (x*c) (x*a+y*b)) (y*a) ≤ A V a b c * S V x y := by
  have z := ((ordered V hx hy).pair (signed V ha hb hc)).tree asCell
    (R := together S2 (Ak 2)) (fun _ _ _ h => h) (t := last) (by decide +kernel)
  simp only [last,sun,plus,Tree.run,exactPrices,↓reduceIte] at z
  norm_num [ground,cross,asCell,Fin.ofNat] at z
  rwa [mul_comm (A V a b c)]

theorem Astep (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A V (a*y) (S V (x*c) (x*a+y*b)) (S V (x*b) (y*c)) ≤ A V a b c * S V x y := by
  have z := ((ordered V hx hy).pair (signed V ha hb hc)).tree asCell
    (R := together S2 (Ak 2)) (fun _ _ _ h => h) (t := stepA) (by decide +kernel)
  simp only [stepA,sun,plus,Tree.run,exactPrices,↓reduceIte] at z
  norm_num [ground,cross,asCell,Fin.ofNat] at z
  rwa [mul_comm (A V a b c),mul_comm a y]

set_option maxHeartbeats 1800000 in
theorem Lprod (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A V (S V (x*a*d+y*a*e) (y*a*d))
      (S V (x*c*e) (S V (y*b*f+x*c*d) (y*c*d)))
      (S V (x*b*e) (x*a*f+S V (x*b*d+y*c*f) (y*b*d))) ≤
      A V a b c * A V d e f * S V x y := by
  have z := ((ordered V hx hy).pair ((signed V ha hb hc).pair (signed V hd he hf))).tree aas
    (R := together S2 (together (Ak 2) (Ak 2))) (fun _ _ _ h => h) (t := paid)
      (by apply Tree.checked; decide +kernel)
  simp only [paid,sun,plus,Tree.run,exactPrices,↓reduceIte] at z
  norm_num [ground,cross,aas,aa,Fin.ofNat] at z
  rw [mul_comm _ (S V x y)]
  simpa only [mul_assoc] using z

end Shannon.AdmVal
