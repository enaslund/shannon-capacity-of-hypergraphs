module

public import Shannon.Packet

@[expose] public section

/-!
# The final integer comparisons

A row certificate records a lower bound for the contribution of
twenty pairs of nodes, in units of 10⁻¹². Both denominators in the
row are independent of the entry, the group and the nodes.
-/

namespace Shannon.TernaryCorner
open Finset Quad Tiles Profile
noncomputable section
namespace Scheme

def qDen := Factors.den * (5*Amp.unit^2)^3
def mixDen := 6*qDen^2

def mixNum (w s : J → ℤ) (z : ℤ) :=
  let q := z * ∏ j, 6*((Amp.unit:ℤ)^2 - w j^2)
  (6 * 5^6 * Factors.den * (Amp.unit:ℤ)^10) * (∑ j, w j^2 * s j) +
    5 * q * (5*qDen - 2*q)

private theorem blend_eq (w s : J → ℤ) (z : ℤ) :
    blend (fun j => (w j : ℝ) / Amp.unit) (fun j => (s j : ℝ) / Factors.den)
      (z / (Factors.den:ℝ)) = (mixNum w s z : ℝ) / mixDen := by
  have d : (0:ℝ) < Amp.unit := by norm_num [Amp.unit,scale]
  have e : (0:ℝ) < Factors.den := by norm_num [Factors.den,scale]
  have v (j : J) : (6/5)*(1-((w j:ℝ)/Amp.unit)^2) =
      (6*((Amp.unit:ℝ)^2 - (w j:ℝ)^2)) / (5*(Amp.unit:ℝ)^2) := by field_simp
  have u (j : J) : ((w j:ℝ)/Amp.unit)^2 * (s j / (Factors.den:ℝ)) =
      ((w j:ℝ)^2*s j) * ((Amp.unit:ℝ)^2*Factors.den)⁻¹ := by field_simp
  simp only [blend,v,u,← sum_mul,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    mixNum,mixDen,qDen,Int.cast_mul,Int.cast_prod,Int.cast_sum,Int.cast_pow,
    Int.cast_add,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

variable (a : Scheme) (i : J)

/-- Keep the row index syntactically independent of the column index
so the kernel can share the packed evaluations across all columns. -/
def atNum (x y : Node) :=
  mixNum (fun j => (Amp.magnitude (a.w j) (x,y) : ℤ))
    (fun j => (a.solo j).raw (alone i j) x y) (a.joint.raw (whole i) x y)

theorem at_eq (x y : Node) : a.price i (x,y) = a.atNum i x y / (mixDen:ℝ) := by
  rw [atNum,← blend_eq]
  simp only [Int.cast_natCast,Amp.at_node,price,W,Packet.price,blend,
    (by decide : Even 2).pow_abs]

def rowNum (x : Node) := ((scale:ℤ) + abscissa x) * b x.1 *
  ∑ y : Node, (b y.1 : ℤ) * a.atNum i x y
def rowDen := 4 * scale^3 * mixDen

def Meets (x : Node) (r : ℕ) := (r : ℤ) * rowDen ≤ 10^12 * a.rowNum i x
instance (x r) : Decidable (a.Meets i x r) := by unfold Meets; infer_instance

theorem row_eq (x : Node) :
    (∑ y : Node, weight (x,y) * a.price i (x,y)) = a.rowNum i x / (rowDen:ℝ) := by
  simp only [rowNum,rowDen,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_sum,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_sum,div_eq_mul_inv,sum_mul]
  have d : (0:ℝ) < mixDen := by
    have h : 0 < mixDen := by decide +kernel
    exact_mod_cast h
  have s := scale_pos
  apply sum_congr rfl
  intro y _
  rw [weight,mass,mass,coord_eq,at_eq]
  field_simp
  ring

variable {a i}

theorem Meets.bound {x r} (h : a.Meets i x r) : (r : ℝ) / 10^12 ≤
    ∑ y : Node, weight (x,y) * a.price i (x,y) := by
  have d : 0 < rowDen := by decide +kernel
  rw [row_eq,div_le_div_iff₀ (by norm_num) (by exact_mod_cast d),mul_comm _ ((10:ℝ)^12)]
  exact_mod_cast h

structure Certified (a : Scheme) (i : J) (v : Node → ℕ) : Prop where
  valid : a.Valid i
  checks : ∀ x, a.Meets i x (v x)

def allowance := (2*26*δ + 5*tol)*2000000

theorem Certified.lower {v} (h : a.Certified i v) :
    (∑ x, v x : ℕ) / (10^12 : ℝ) - allowance ≤ plane (a.value i) - 5*tol*2000000 := by
  have s := sum_le_sum (s := univ) fun x _ => (h.checks x).bound
  rw [← Fintype.sum_prod_type (f := fun p => weight p * a.price i p)] at s
  simp only [div_eq_mul_inv,← sum_mul] at s
  rw [Nat.cast_sum,div_eq_mul_inv,allowance]
  have t := h.valid.approx.average
  push_cast at t
  linarith

/-- A bound for any three schemes passing the finite tests. -/
theorem capacity_lower {g : J → Scheme} {v : J → Node → ℕ}
    (h : ∀ i, (g i).Certified i (v i)) :
    (((∑ i, ∑ x, v i x : ℕ) : ℝ) / 10^12 - 3 * allowance) / 0.999^2 ≤ capacity corner := by
  have u := transfer (s := fun i => (g i).value i) (M := fun _ => 2000000)
    (n := 3) first (fun i => (h i).valid.priced) (fun i => (h i).valid.approx.major)
  have r := (sum_le_sum (s := univ) fun i _ => (h i).lower).trans u
  simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at r
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ cost_nn cost 2)
    (show 0 ≤ capacity corner by exact le_trans zero_le_one (one_le_capacity corner_diag))
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.999^2), mul_comm (capacity corner)]
  simpa only [div_eq_mul_inv] using r.trans b

end Scheme
end
end Shannon.TernaryCorner
