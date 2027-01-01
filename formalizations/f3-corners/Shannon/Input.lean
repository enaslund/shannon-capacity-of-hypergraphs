module

public import Shannon.Density

@[expose] public section

/-!
# Initial weights for a table

In a column of a patch the argument of the density is
(c + v x + w (1+x)y) / 36. The variation has majorant
(6 |v| + 15 |w|) / 144. Grouping the initial weights by
observer leaves only three factors to read on every entry.
-/

namespace Shannon.TernaryCorner.Profile
open Finset Tiles Quad Table CRT

structure Column where
  c : ℤ
  v : ℤ
  w : ℤ

def col (u : Patch) (j : J) : Column :=
  let a (i) := if negative u j then -vert u i j else vert u i j
  ⟨2*a 0 + a 1 + a 2 - 36, -2*a 0 + a 1 + a 2, a 2 - a 1⟩

def radius (a : Column) := 6*a.v.natAbs + 15*a.w.natAbs

def res (u : Patch) (j : J) (r : Trit) := if negative u j then -r else r

def position (a : Column) (p : Pair) :=
  a.c * (scale:ℤ)^2 + a.v * abscissa p.1 * (scale:ℤ) +
    a.w * ((scale:ℤ)+abscissa p.1) * abscissa p.2

def denom : Sample → ℕ
  | none => unit 144
  | some _ => unit (36*scale^2)

def digitValue (u : Patch) (j : J) (s : Sample) (r : ℕ) :=
  let a := col u j
  let t := res u j (r : Trit)
  match s with
  | some p => (num t (position a p) (36*scale^2)).natAbs
  | none => norm t (4*a.c) 144 (radius a)

variable {b : ℕ}

def initial (I : Fin b → Patch) (s : Sample) (j : J) (r : ℕ) :=
  let z := ∏ k, Fold.memo (digitValue (I k) j s) (digit r k.val)
  rounded (z^4) ((denom s ^ b)^4) s

noncomputable section
def vary (a : Column) (p : Point) :=
  4 * (a.v : ℝ) * p.1 + 4 * (a.w : ℝ) * (1+p.1) * p.2

private theorem vary_major (a) : Major (vary a) (radius a) := by
  have h := ((Major.const (4 * (a.v:ℝ))).mul Major.x).add
    (((Major.const (4 * (a.w:ℝ))).mul ((Major.const 1).add Major.x)).mul Major.y)
  apply h.mono
  simp only [radius,ρ,abs_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  norm_num
  linarith

private theorem arg_eq (u j p) :
    arg u j p = ((↑(4*(col u j).c) : ℝ) + vary (col u j) p) / 144 := by
  unfold arg phase Tiles.dot vary col
  cases e : negative u j <;> simp [shape] <;> ring

private theorem at_pair (u j p) :
    arg u j (loc p) = (position (col u j) p : ℝ) / ((36*scale^2 : ℕ) : ℝ) := by
  rw [arg_eq]
  simp only [position,vary,loc,coord_eq,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have := scale_pos
  field_simp
  ring

theorem major_law (u j) (r : ℕ) : Major (fun p => law f u p j (r:Trit))
    (digitValue u j none r / (denom none : ℝ)) := by
  have h := major (res u j (r:Trit)) (4*(col u j).c)
    (by decide : 0 < 144) (vary_major (col u j))
  simpa only [law,arg_eq,digitValue,denom,res,Nat.cast_ofNat] using h

theorem value_law (u j r p) :
    digitValue u j (some p) r / (denom (some p) : ℝ) = |law f u (loc p) j (r:Trit)| := by
  simp only [law,at_pair,eval _ _ (show 0 < 36*scale^2 by decide),
    digitValue,denom,res,Nat.cast_natAbs,Int.cast_abs,abs_div,abs_of_nonneg
      (Nat.cast_nonneg (α := ℝ) (unit (36*scale^2)))]

def laws (I : Fin b → Patch) (p : Point) (k : Fin b) := law f (I k) p

theorem sample_initial (I : Fin b → Patch) (j r) :
    Sampled (fun p => base (laws I p) j r) (fun s => initial I s j r) := by
  let v (s : Sample) := ∏ k, digitValue (I k) j s (digit r k.val)
  simp only [initial,Fold.memo_eq]
  refine sampled (f := fun p => base (laws I p) j r) (fun s => v s ^ 4) (fun s => (denom s ^ b)^4) ?_ ?_ ?_
  · intro s
    have e : 0 < denom s := by cases s <;> simp only [denom] <;> decide +kernel
    positivity
  · intro p
    have z : (v (some p) : ℝ) / (denom (some p) : ℝ)^b =
        |∏ k, laws I (loc p) k j (trit r k.val)| := by
      simp only [v,laws,trit,Nat.cast_prod,abs_prod,← value_law,prod_div_distrib,
        prod_const,card_univ,Fintype.card_fin]
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← div_pow,z,(by decide : Even 4).pow_abs]
    rfl
  · have h := (Major.prod univ (fun k _ => major_law (I k) j (digit r k.val))).pow 4
    simpa only [base,laws,trit,v,Nat.cast_pow,Nat.cast_prod,prod_div_distrib,
      prod_const,card_univ,Fintype.card_fin,div_pow] using! h

end
end Shannon.TernaryCorner.Profile
