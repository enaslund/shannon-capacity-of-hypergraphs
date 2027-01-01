module

public import Shannon.Packing

@[expose] public section

/-!
# Quartic amplitudes on the square

Each quartic uses 152 bits. A field of width w represents a
signed numerator with bias 2^(w-1) and denominator 16384.
Before applying the unsigned dot product we use a common bias
of 32768 and shift the monomials as well.
-/

namespace Shannon.TernaryCorner
open Finset Quad Packing

def Quad.abscissa (x : Node) : ℤ := if x.2 then a x.1 else -(a x.1 : ℤ)

theorem Quad.coord_eq (x : Node) : coord x = abscissa x / (scale : ℝ) := by
  simp [coord,abscissa,apply_ite]

namespace Amp

def dx (i : ℕ) := ![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4] (Fin.ofNat 15 i)
def dy (i : ℕ) := ![0,1,2,3,4,0,1,2,3,0,1,2,0,1,0] (Fin.ofNat 15 i)
def degree (i) := dx i + dy i
theorem deg : ∀ i : K, degree i.val ≤ 4 := by decide +kernel

def width (i : ℕ) := ![16, 12, 10, 8, 6, 14, 12, 10, 9, 11, 10, 9, 9, 9, 7] (Fin.ofNat 15 i)
def offset (i : ℕ) := ![0, 16, 28, 38, 46, 52, 66, 78, 88, 97, 108, 118, 127, 136, 145] (Fin.ofNat 15 i)

def field (c i : ℕ) :=
  let b := Nat.shiftLeft 1 (Nat.sub (width i) 1)
  let v := Nat.land (Nat.shiftRight c (offset i)) (Nat.sub (Nat.mul 2 b) 1)
  Nat.add v (Nat.sub 32768 b)

def read (c i : ℕ) := Nat.land (field c i) 65535
def coeff (c i : ℕ) := (read c i : ℤ) - 32768
def unit := 16384 * scale^4
def basis (p : Pair) (i : ℕ) :=
  ((scale : ℤ)^4 + abscissa p.1 ^ dx i * abscissa p.2 ^ dy i *
    (scale : ℤ)^(4-degree i)).toNat

def dist (x y : ℕ) := Nat.add (Nat.sub x y) (Nat.sub y x)

def magnitude (c : ℕ) (p : Pair) :=
  dist (Nat.add (Packing.dot (read c) (basis p)) (491520 * scale^4))
    (Nat.add (Nat.mul (collect (read c)) (scale^4)) (Nat.mul 32768 (collect (basis p))))

def norm (c : ℕ) := collect fun i =>
  (coeff c i).natAbs * (3*2^71)^degree i * scale^(4-degree i)

def value (c : ℕ) : Sample → ℕ
  | some p => magnitude c p
  | none => norm c

def approx (n c : ℕ) (s : Sample) :=
  rounded (Nat.pow (value c s) n) (Nat.pow unit n) s

noncomputable section
def poly (c : ℕ) (p : Point) : ℝ :=
  (∑ i : K, (coeff c i.val : ℝ) * power (dx i.val) (dy i.val) p) / 16384

private theorem read_bound (c i) : read c i ≤ 2^16 := by
  change (field c i &&& 2^16-1) ≤ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_lt _ (by decide)).le

private theorem basis_eq (p : Pair) (i : K) :
    (basis p i.val : ℝ) = (1+power (dx i.val) (dy i.val) (loc p)) * (scale:ℝ)^4 ∧
      basis p i.val ≤ 2*scale^4 := by
  let t := power (dx i.val) (dy i.val) (loc p)
  have u : |t| ≤ 1 := by
    dsimp [t,power,loc]
    rw [abs_mul,abs_pow,abs_pow]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (coord_unit _))).trans
        (pow_le_one₀ (abs_nonneg _) (coord_unit _))
  let z := (scale : ℤ)^4 + abscissa p.1 ^ dx i.val * abscissa p.2 ^ dy i.val *
    (scale : ℤ)^(4-degree i.val)
  have hz : (z : ℝ) = (1+t)*(scale:ℝ)^4 := by
    have s := scale_pos
    simp only [z,t,power,loc,coord_eq,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast,div_pow,div_mul_div_comm,← pow_add,add_mul,one_mul]
    rw [div_mul_eq_mul_div,eq_comm (a := (scale:ℝ)^4 + _)]
    congr 1
    rw [div_eq_iff (pow_ne_zero _ s.ne'),mul_assoc _ ((scale:ℝ)^(4-degree i.val)),
      ← pow_add,show dx i.val + dy i.val = degree i.val from rfl,Nat.sub_add_cancel (deg i)]
  have pos : 0 ≤ z := by
    apply (Int.cast_nonneg_iff (R := ℝ)).mp
    rw [hz]
    exact mul_nonneg (by linarith [(abs_le.mp u).1]) (by positivity)
  have eq : (basis p i.val : ℝ) = (1+t)*(scale:ℝ)^4 := by
    rw [← hz,← Int.toNat_of_nonneg pos,Int.cast_natCast]
    rfl
  refine ⟨eq,?_⟩
  have t' := eq.trans_le (mul_le_mul_of_nonneg_right
    (show 1+t ≤ 2 by linarith [(abs_le.mp u).2]) (by positivity))
  exact_mod_cast t'

private theorem cast_dist (a b) : (dist a b : ℝ) = |(a : ℝ)-b| := by
  change (↑(a-b + (b-a) : ℕ) : ℝ) = _
  rcases le_total a b with e|e
  · rw [Nat.sub_eq_zero_of_le e,zero_add,Nat.cast_sub e,abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast e)
  · rw [Nat.sub_eq_zero_of_le e,add_zero,Nat.cast_sub e,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast e)

theorem at_node (c p) : (magnitude c p : ℝ) / unit = |poly c (loc p)| := by
  have dot := dot_eq (read c) (basis p) fun i j =>
    Nat.mul_le_mul (read_bound _ _) (basis_eq p j).2
  have t (i : K) :
      (read c i.val : ℝ) * basis p i.val + 32768*(scale:ℝ)^4 -
        (read c i.val * (scale:ℝ)^4 + 32768*basis p i.val) =
      (coeff c i.val : ℝ) * power (dx i.val) (dy i.val) (loc p) * (scale:ℝ)^4 := by
    rw [(basis_eq p i).1,coeff,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    ring
  have r := sum_congr (s₁ := univ) rfl (fun i _ => t i)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← sum_mul,← mul_sum] at r
  rw [magnitude,cast_dist,dot,collect_eq,collect_eq]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_sum]
  rw [show (491520:ℝ)*scale^4 = 15*(32768*(scale:ℝ)^4) by ring,r,abs_mul,
    abs_of_nonneg (pow_nonneg scale_pos.le 4),unit,poly,abs_div]
  have s := scale_pos
  push_cast
  norm_num
  field_simp

theorem major (c : ℕ) : Major (poly c) (norm c / (unit:ℝ)) := by
  let w (i : K) := |(coeff c i.val : ℝ)| * ρ ^ degree i.val
  have a (i : K) : Major (fun p => (coeff c i.val : ℝ) * power (dx i.val) (dy i.val) p) (w i) :=
    (Major.const _).mul (Major.mon _ _)
  have b := (Major.sum univ (fun i _ => a i)).mul (Major.const (16384:ℝ)⁻¹)
  suffices r : norm c / (unit:ℝ) = (∑ i, w i) / 16384 by
    rw [r]
    unfold poly
    simpa only [div_eq_mul_inv,abs_of_pos (by norm_num : (0:ℝ) < 16384⁻¹)] using b
  rw [norm,collect_eq,unit]
  push_cast
  have s := scale_pos
  field_simp
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp [w]
  rw [Nat.cast_natAbs,Int.cast_abs,show (7083549724304467820544:ℝ) = ρ*scale by norm_num [ρ,scale],
    mul_pow,mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le (deg _)]
  ring

theorem sample (c : ℕ) {n} (hn : Even n) : Sampled (fun p => poly c p ^ n) (approx n c) := by
  refine sampled (fun p => value c p ^ n) (fun _ => unit^n) (fun _ => ?_) (fun p => ?_) ?_
  · have : 0 < scale := by decide
    unfold unit
    positivity
  · rw [value,Nat.cast_pow,Nat.cast_pow,← div_pow,at_node,hn.pow_abs]
  · rw [value,Nat.cast_pow,Nat.cast_pow,← div_pow]
    exact (major c).pow n
end
end Amp
end Shannon.TernaryCorner
