module

public import Shannon.WaveLift

@[expose] public section

/-!
# Four levels of signed comparisons

Each signed comparison uses a separate program. The first result
determines the arm weight in the second comparison. All intermediate
estimates are increasing in the previously certified quantities.
-/

namespace Shannon.Axial.Wave
open Tensor Target Tangent

open Shannon.Axial.Wave.Masks

variable (b : Book) (M : Market)

open Layer.Active.Projective

/-- The first three steps have individual signed programs.
At each later step we use the common signed supporting line. -/
def tower (r r₂ r₃ : Program) (s : List ℕ) : ℕ → Price × Price
  | 0 => (N 1,N 4)
  | n+1 =>
    let (a,c) := tower r r₂ r₃ s n
    let t := c+a
    (Axial.line b (s[n]?.getD 0) (N (2^(n+1))) a,
      N 4 * (if n < 3 then Masks.run b (if n=0 then r else if n=1 then r₂ else r₃) t
             else t + Price.direct (ref b) 1))

lemma tower_ok (r r₂ r₃ : Program) (s : List ℕ) (n : ℕ) :
    M.Valid b (tower b r r₂ r₃ s n).1 (pt M.V n) ∧
    M.Valid b (tower b r r₂ r₃ s n).2 (total M.V n) := by
  have four : M.Valid b (N 4) 4 := by simpa using M.num b (by decide : 0 < 4)
  induction n with
  | zero => exact ⟨M.one b,four⟩
  | succ n h =>
    have d := M.num b (by positivity : 0 < 2^(n+1))
    rw [Nat.cast_pow,Nat.cast_ofNat] at d
    rw [tower,Layer.Active.Projective.pt,Layer.Active.Projective.total]
    refine ⟨line_ok b M _ d h.1,four.mul ?_⟩
    have t := h.2.add h.1
    split
    · exact Masks.run_ok b M _ t
    · exact (t.add (M.coeff b)).mono (by
        rw [add_comm]
        simpa using rate_line M.V one_pos t.pos)

def armPrice (p r r₂ r₃ : Program) (s : List ℕ) :=
  let g := Masks.run b p (N 2 + Price.direct (ref b) 0)
  let f := (tower b r r₂ r₃ s 15).2 * Price.fixed 1 ((2^17)^2)
  Price.fixed 3 4 * (g * Price.fixed 1 8 + f * Price.fixed 1 8)

lemma arm_ok (p r r₂ r₃ : Program) (s : List ℕ) : M.Valid b (armPrice b p r r₂ r₃ s) (arm M.V M.q) := by
  have g : M.Valid b _ (gateValue M.V M.q) := Masks.run_ok b M p ((M.two b).add (M.pointCost b))
  have a : M.Valid b (Price.fixed 3 4) (3/4) := by
    simpa using M.fixed b (by decide : 0 < 3) (by decide : 0 < 4)
  have d : M.Valid b (Price.fixed 1 8) (1/8) := by
    simpa using M.fixed b (by decide : 0 < 1) (by decide : 0 < 8)
  have f := (tower_ok b M r r₂ r₃ s 15).2.mul
    (M.fixed b (by decide : 0 < 1) (by decide : 0 < (2^17)^2))
  rw [Nat.cast_one,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,mul_one_div] at f
  have z := a.mul ((g.mul d).add (f.mul d))
  rw [mul_one_div,mul_one_div] at z
  exact z

def scoreRow (p r r₂ r₃ : Program) (s : List ℕ) (q : Program) (u v : Lift) :=
  let a := armPrice b p r r₂ r₃ s
  let h := follow b u 8 (a,normalized b q 1 32 a)
  let z := follow b v 16 h
  (Price.fixed 3 4 * z.2 + Price.fixed 3020 12483 * h.2) * Price.inverse (ref b) 4

lemma scoreRow_ok (p r r₂ r₃ : Program) (s : List ℕ) (q : Program) (u v : Lift) :
    M.Valid b (scoreRow b p r r₂ r₃ s q u v) 1 := by
  have a := arm_ok b M p r r₂ r₃ s
  have t := normalized_ok b M q (by decide : 0 < 1) (by decide : 0 < 32) a
  rw [Nat.cast_one,Nat.cast_ofNat,← second] at t
  have h : ValidPair b M 0 (armPrice b p r r₂ r₃ s,normalized b q 1 32 (armPrice b p r r₂ r₃ s)) := ⟨a,t⟩
  have c := follow_ok b M u h
  have e := follow_ok b M v c
  have g : M.Valid b (Price.fixed 3 4) (3/4) := by
    simpa using M.fixed b (by decide : 0 < 3) (by decide : 0 < 4)
  have f : M.Valid b (Price.fixed 3020 12483) (3020/12483) := by
    simpa using M.fixed b (by decide : 0 < 3020) (by decide : 0 < 12483)
  have z := (g.mul e.2).add (f.mul c.2)
  exact (z.mul (M.inverse b 4)).mono (mul_inv_cancel₀ z.pos.ne').le

end Shannon.Axial.Wave
