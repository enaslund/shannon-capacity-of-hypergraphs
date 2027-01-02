module

public import Shannon.Fixed.Weights
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic

@[expose] public section

/-! # Coefficients for cyclic addition in characteristic two

In a cyclic group of order q a power of two, the coefficient of degree
q−1 in (1+X)ⁿ is periodic in n, with a single nonzero residue.
-/

namespace Shannon.Dyad
open Finset Polynomial

abbrev F := ZMod 2
abbrev Space (q n : ℕ) := Fin n → ZMod q

variable {q n : ℕ} [NeZero q]

lemma periodic (hq : ∃ k : ℕ, q = 2^k) (a : ℕ) :
    (((X+1 : F[X])^a).coeff (q-1)) = if a % q = q-1 then 1 else 0 := by
  have hp := NeZero.pos q
  have he : (X+1 : F[X])^q = X^q+1 := by
    obtain ⟨k,rfl⟩ := hq
    rw [add_pow_char_pow,one_pow]
  have hi (a b : ℕ) :
      (((X+1 : F[X])^(a+q*b)).coeff (q-1)) = ((X+1 : F[X])^a).coeff (q-1) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,← add_assoc,pow_add,he,mul_add,mul_one,coeff_add,coeff_mul_X_pow',
        ite_eq_right (by omega),zero_add,ih]
  have h := hi (a % q) (a/q)
  rw [Nat.mod_add_div] at h
  rw [h,coeff_X_add_one_pow]
  split
  · rename_i h; rw [h,Nat.choose_self]; simp
  · have := Nat.mod_lt a hp
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

noncomputable def coef (x : ZMod q) (i : Fin q) : F := ((X+1 : F[X])^x.val).coeff i.val

lemma three_coeff (p r s : F[X]) :
    ((p*r*s).coeff (q-1)) =
      ∑ e : Triple q, p.coeff e.a * r.coeff e.b * s.coeff e.c := by
  have hq := NeZero.pos q
  rw [coeff_mul]
  simp_rw [coeff_mul,sum_mul]
  rw [sum_sigma']
  symm
  apply sum_bij (fun e _ => ⟨(e.a.val + e.b.val,e.c.val),(e.a.val,e.b.val)⟩)
  · intro e _
    simp [mem_sigma,mem_antidiagonal,e.total]
  · rintro ⟨a,b,c,h⟩ _ ⟨d,e,f,g⟩ _ h'
    simp at h'
    obtain ⟨⟨_,h₃⟩,h₁,h₂⟩ := h'
    have ha := Fin.ext h₁
    have hb := Fin.ext h₂
    have hc := Fin.ext h₃
    subst a b c; rfl
  · rintro ⟨⟨u,c⟩,a,b⟩ h
    simp only [mem_sigma,mem_antidiagonal] at h
    obtain ⟨h,rfl⟩ := h
    exact ⟨⟨⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,h⟩,mem_univ _,rfl⟩
  · intros; rfl

lemma coefficient (hq : ∃ k : ℕ, q = 2^k) (x y z : ZMod q) :
    (if x+y+z = -1 then (1:F) else 0) =
      ∑ e : Triple q, coef x e.a * coef y e.b * coef z e.c := by
  unfold coef
  rw [← three_coeff,← pow_add,← pow_add,periodic hq]
  have hp := NeZero.pos q
  have h : x+y+z = -1 ↔ (x.val+y.val+z.val) % q = q-1 := by
    have he : ((q-1:ℕ) : ZMod q) = -1 := by
      rw [Nat.cast_sub hp,Nat.cast_one,ZMod.natCast_self,zero_sub]
    rw [← he,← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,
      ← ZMod.natCast_zmod_val z,← Nat.cast_add,← Nat.cast_add,ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    simp [Nat.mod_eq_of_lt (by omega : q-1 < q)]
  simp only [h]

noncomputable def mono (x : Space q n) (d : Word q n) : F := ∏ i, coef (x i) (d i)

lemma indicator (hq : ∃ k : ℕ, q = 2^k) (x y z : Space q n) :
    (if x+y+z = -1 then (1:F) else 0) =
    ∑ e : Fin n → Triple q,
      mono x (fun i => (e i).a) * mono y (fun i => (e i).b) * mono z (fun i => (e i).c) := by
  have h := Fintype.prod_sum (fun (i : Fin n) (e : Triple q) =>
    coef (x i) e.a * coef (y i) e.b * coef (z i) e.c)
  simp only [← coefficient hq,prod_mul_distrib,Fintype.prod_ite_zero] at h
  unfold mono
  rw [← h]
  split_ifs with e a a
  · simp
  · exact (a fun i => congrFun e i).elim
  · exact (e (funext a)).elim
  rfl

end Shannon.Dyad
