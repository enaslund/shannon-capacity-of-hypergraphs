module

public import Shannon.SeedBound

@[expose] public section

/-!
# Three ordered positions on a four-role or signed alphabet

The high digits of a cell name its role. Its low three bits specify the
positions at which it takes the doubled letter. The two trees use
different orders for these positions on different branches.
-/

noncomputable section
namespace Shannon.Axial.ThreeBits
open Tensor Target Schedule
open scoped NNReal

variable {T : Graph} (V : Global T)

private def role {n : ℕ} (m : ℕ) : Fin (n+1) := Fin.ofNat _ (m/16)
private def digit (m i : ℕ) : Fin 2 := if m.testBit i then 0 else 1

private def mass {n : ℕ} (w : Fin (n+1) → ℝ) (x y z : ℝ) (m : ℕ) :=
  w (role m) * ((if digit m 0 = 0 then x else 1) *
    ((if digit m 1 = 0 then y else 1) * (if digit m 2 = 0 then z else 1)))

private def leaf (m : ℕ) := Seeds.row [] [m]

private def projects {n : ℕ} (M : Model (Fin (n+1))) (es : List Seeds.Entry) :=
  ∀ a ∈ es, ∀ b ∈ es, ∀ c ∈ es,
    M.H (role a.1) (role b.1) (role c.1) →
    S2 (digit a.1 0) (digit b.1 0) (digit c.1 0) →
    S2 (digit a.1 1) (digit b.1 1) (digit c.1 1) →
    S2 (digit a.1 2) (digit b.1 2) (digit c.1 2) → Seeds.compatible a b c

private theorem close {n : ℕ} {M : Model (Fin (n+1))} {w : Fin (n+1) → ℝ}
    {es : List Seeds.Entry} {x y z r : ℝ}
    (hw : ∀ i, 0 < w i) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (good : projects M es)
    (pr : (∀ m, priced V (mass w x y z) (leaf m) (mass w x y z m)) →
      priced V (mass w x y z) es r) :
    r ≤ M.price V w * (Binary.s V x * (Binary.s V y * Binary.s V z)) := by
  have pos (m) : 0 < mass w x y z m := by
    unfold mass
    have := hw (role m)
    split_ifs <;> positivity
  have h := pr fun m => by
    simpa [leaf] using price_row V [m] pos (by simp) (by simp)
  have hp : ∃ i, 0 < w i := ⟨0,hw _⟩
  let X := M.graph w hp
  let Y := Signed.product (Binary.sun y) (Binary.sun z)
  let B := Signed.product (Binary.sun x) Y
  rw [M.eq V hp, Binary.s, Binary.s, Binary.s,
    ← V.multiply _ _ Y rfl, ← V.multiply _ _ B rfl, ← V.multiply X B (Signed.product X B) rfl]
  refine Region.Has.bound h _ (fun a =>
    (role a.1,digit a.1 0,digit a.1 1,digit a.1 2)) ?_ ?_
  · intro a b c ha hb hc he
    exact good a ha b hb c hc he.1 he.2.1 he.2.2.1 he.2.2.2
  · intro a _
    change (( (w (role a.1)).toNNReal * ((if digit a.1 0 = 0 then x.toNNReal else 1) *
      ((if digit a.1 1 = 0 then y.toNNReal else 1) *
       (if digit a.1 2 = 0 then z.toNNReal else 1))) : ℝ≥0) : ℝ) = mass w x y z a.1
    unfold mass
    split_ifs <;> simp only [NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ (hw _).le,
      Real.coe_toNNReal _ hx.le, Real.coe_toNNReal _ hy.le, Real.coe_toNNReal _ hz.le]

private def four :=
  merge true
    (merge true
      (merge true (merge false (leaf 22) (leaf 55)) (merge false (leaf 38) (leaf 7)))
      (merge false (merge true (merge true (leaf 21) (leaf 37)) (leaf 52)) (leaf 6)))
    (merge false
      (merge true (merge true (merge true (leaf 19) (leaf 35)) (leaf 49))
        (merge false (merge true (merge false (leaf 16) (leaf 50)) (leaf 32)) (leaf 1)))
      (leaf 4))

private def three :=
  merge true
    (merge true
      (merge true (leaf 39) (merge false (leaf 22) (leaf 7)))
      (merge false (merge true (leaf 21) (leaf 36)) (leaf 6)))
    (merge false
      (merge true (merge true (leaf 19) (leaf 33))
        (merge false (merge true (leaf 34) (leaf 16)) (leaf 1)))
      (leaf 4))

set_option maxHeartbeats 4000000 in
private theorem check_four : projects shell four := by
  unfold projects shell
  dsimp only
  unfold Seeds.H Seeds.compatible S2
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check_three : projects signed three := by
  unfold projects signed
  dsimp only
  unfold Ak Seeds.compatible S2
  decide +kernel

def fourPrice (c t m x y z : ℝ) :=
  let l := S V (t*(y*z)+m*(x*(y*z))) (m*(y*z)+c*(x*(y*z)))
  let r := S V (S V (t*(x*z)) (m*(x*z))) (m*z) + c*(y*z)
  let u := S V (S V (t*(x*y)) (m*(x*y))) (m*x)
  let v := S V (t+m*y) m + c*x
  S V (S V l r) (S V u v + c*z)

def threePrice (c a b x y z : ℝ) :=
  let l := S V (b*(x*(y*z))) (a*(y*z)+c*(x*(y*z)))
  let r := S V (a*(x*z)) (b*z) + c*(y*z)
  let u := S V (a*(x*y)) (b*x)
  let v := S V (b*y) a + c*x
  S V (S V l r) (S V u v + c*z)

variable {c t m a b x y z : ℝ}

theorem four_bound (hc : 0 < c) (ht : 0 < t) (hm : 0 < m)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    fourPrice V c t m x y z ≤ shellCost V c t m *
      (Binary.s V x * (Binary.s V y * Binary.s V z)) := by
  apply close V (w := ![c,t,m,m]) (by intro i; fin_cases i <;> assumption) hx hy hz check_four
  intro p
  have h := ((((p 22).add (p 55)).ordered ((p 38).add (p 7))).ordered
    ((((p 21).ordered (p 37)).ordered (p 52)).add (p 6))).ordered
    (((((p 19).ordered (p 35)).ordered (p 49)).ordered
      ((((p 16).add (p 50)).ordered (p 32)).add (p 1))).add (p 4))
  simp [mass,role,digit,Nat.testBit] at h
  exact h

theorem three_bound (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    threePrice V c a b x y z ≤ A V c a b *
      (Binary.s V x * (Binary.s V y * Binary.s V z)) := by
  apply close V (w := ![c,a,b]) (by intro i; fin_cases i <;> assumption) hx hy hz check_three
  intro p
  have h := (((p 39).ordered ((p 22).add (p 7))).ordered
    (((p 21).ordered (p 36)).add (p 6))).ordered
    ((((p 19).ordered (p 33)).ordered
      (((p 34).ordered (p 16)).add (p 1))).add (p 4))
  simp [mass,role,digit,Nat.testBit] at h
  exact h

end Shannon.Axial.ThreeBits
