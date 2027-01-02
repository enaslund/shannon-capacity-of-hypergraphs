module

public import Corners.Transfer.Colors
public import Corners.Integer.Orbit
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Encoding finite integer windows with room for translations -/

@[expose] public section
noncomputable section
namespace Corners.Transfer
open Orbit Finset ZMod
open scoped Classical BigOperators

variable {A : Type} {m n : ℕ}

lemma double_mean {m : ℕ} [NeZero m] (P : ZMod m → ZMod m → Prop) :
    (𝔼 x, 𝔼 y, if P x y then (1:ℝ) else 0) =
      ((univ.filter fun z : ZMod m × ZMod m => P z.1 z.2).card : ℝ) / (m:ℝ)^2 := by
  rw [← sum_boole,Fintype.sum_prod_type]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div,
    ZMod.card, sq]
  field_simp

lemma shift_mean [NeZero m] (P : Test A (ZMod m)) (a b c : ZMod m) :
    score P (a+b-c) =
      𝔼 x, 𝔼 y, if P.ok (x+a) (y+b) (x+y+c) then 1 else 0 := by
  symm
  refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x =>
    Fintype.expect_equiv (Equiv.addRight b) _ _ fun y => ?_
  rw [Equiv.coe_addRight, Equiv.coe_addRight, show x+a+(y+b)-(a+b-c) = x+y+c by abel]

abbrev Cycle (n : ℕ) := ZMod (16*n+1)

def passes (P : Test A ℤ) (n : ℕ) :=
  (boxInt n ×ˢ boxInt n).filter fun z => P.ok z.1 z.2 (z.1+z.2)

def encode (P : Test A ℤ) (n : ℕ) : Test (Bool × A) (Cycle n) where
  left u := (decide (u.valMinAbs ∈ boxInt n), P.left u.valMinAbs)
  right v := (decide (v.valMinAbs ∈ boxInt n), P.right v.valMinAbs)
  third w := (true, P.third w.valMinAbs)
  allow a b c := a.1 ∧ b.1 ∧ P.allow a.2 b.2 c.2

lemma encode_ok (P : Test A ℤ) (u v w : Cycle n) :
    (encode P n).ok u v w ↔ u.valMinAbs ∈ boxInt n ∧ v.valMinAbs ∈ boxInt n ∧
      P.ok u.valMinAbs v.valMinAbs w.valMinAbs := by
  simp [encode,Test.ok]

lemma restore {j : ℤ} (hj : -8*(n:ℤ) ≤ j ∧ j ≤ 8*n) :
    (j : Cycle n).valMinAbs = j :=
  (valMinAbs_spec _ _).mpr ⟨rfl,by constructor <;> omega⟩

lemma score_lower (P : Test A ℤ) (n : ℕ) :
    ((passes P n).card:ℝ) / (16*n+1:ℝ)^2 ≤ score (encode P n) 0 := by
  let f (z : ℤ × ℤ) : Cycle n × Cycle n := (z.1,z.2)
  have mem {z : ℤ × ℤ} (hz : z ∈ passes P n) :
      (f z).1.valMinAbs = z.1 ∧ (f z).2.valMinAbs = z.2 ∧
        ((f z).1+(f z).2).valMinAbs = z.1+z.2 := by
    obtain ⟨⟨ha,hb⟩,_⟩ := (show (z.1 ∈ boxInt n ∧ z.2 ∈ boxInt n) ∧ _ from
      ⟨mem_product.mp (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    simp only [boxInt,mem_Icc] at ha hb
    simp only [f,← Int.cast_add]
    exact ⟨restore (by omega),restore (by omega),restore (by omega)⟩
  rw [score,double_mean]
  push_cast
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr <| card_le_card_of_injOn f ?_ ?_) (by positivity)
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := mem hz
    rw [mem_coe,mem_filter,sub_zero,encode_ok,h₁,h₂,h₃]
    exact ⟨mem_univ _, (mem_product.mp (mem_filter.mp hz).1).1,
      (mem_product.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
  intro x hx y hy hxy
  exact Prod.ext ((mem hx).1.symm.trans ((congrArg (fun z => z.1.valMinAbs) hxy).trans (mem hy).1))
    ((mem hx).2.1.symm.trans ((congrArg (fun z => z.2.valMinAbs) hxy).trans (mem hy).2.1))

lemma decode {P : Test A ℤ} {u v : Cycle n} {a b c : ℤ}
    (ha : -(n:ℤ) ≤ a ∧ a ≤ n) (hb : -(n:ℤ) ≤ b ∧ b ≤ n) (hc : -(n:ℤ) ≤ c ∧ c ≤ n)
    (h : (encode P n).ok (u+a) (v+b) (u+v+c)) :
    P.ok (u.valMinAbs+a) (v.valMinAbs+b) (u.valMinAbs+v.valMinAbs+c) := by
  obtain ⟨hu,hv,hp⟩ := (encode_ok _ _ _ _).mp h
  have aux (x : Cycle n) (j : ℤ) (hj : -(n:ℤ) ≤ j ∧ j ≤ n)
      (hx : (x+j).valMinAbs ∈ boxInt n) :
      (x+j).valMinAbs = x.valMinAbs + j ∧ (-2*(n:ℤ) ≤ x.valMinAbs ∧ x.valMinAbs ≤ 2*n) := by
    rw [boxInt,mem_Icc] at hx
    have e : x.valMinAbs = (x+j).valMinAbs - j := (valMinAbs_spec _ _).mpr
      ⟨by simp, by constructor <;> omega⟩
    omega
  obtain ⟨e,hu'⟩ := aux u a ha hu
  obtain ⟨f,hv'⟩ := aux v b hb hv
  rw [e,f,(valMinAbs_spec (u+v+(c:Cycle n)) (u.valMinAbs+v.valMinAbs+c)).mpr
    ⟨by simp,by constructor <;> omega⟩] at hp
  exact hp

end Corners.Transfer
