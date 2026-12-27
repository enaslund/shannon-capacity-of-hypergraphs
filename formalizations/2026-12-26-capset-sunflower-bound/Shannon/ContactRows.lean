module

public import Shannon.AxialRows

@[expose] public section

/-!
# Rows from supporting lines

In a signed row, the difference of the two arm coefficients is a
rational number. Track its numerator and denominator exactly, using
logarithmic prices only for the positive center coefficient.
-/

namespace Shannon.Axial
open Tensor Target Tangent

namespace Tilt

structure State where
  num : ℕ
  den : ℕ
  price : Price

def gap (i : ℕ) :=
  if 2*tick i ≤ 1000000000 then 1000000000-2*tick i else 2*tick i-1000000000

variable (b : Book)

def initial (i : ℕ) : State :=
  ⟨gap i,1000000000,rest i * ratio b i⟩

def step (s : State) (i : ℕ) : State :=
  ⟨gap i*s.num,1000000000*s.den,Y b i*s.price +
    rest i * ratio b i * Price.fixed (s.den+s.num) (2*s.den)⟩

def row (i : ℕ) (is : List ℕ) :=
  (is.foldl (step b) (initial b i)).price * Price.inverse (ref b) 1

variable (M : Market)

private lemma gap_value (i : ℕ) : (gap i:ℝ)/1000000000 = |1-2*(M.t i).p| := by
  rw [M.chosen,Grid.freq,← show tick i = Grid.tick grid i from rfl]
  unfold gap
  split
  next h =>
    have a : (2:ℝ)*tick i ≤ 1000000000 := by exact_mod_cast h
    rw [Nat.cast_sub h,abs_of_nonneg (by linarith)]
    push_cast
    ring
  next h =>
    have a : (1000000000:ℝ) ≤ 2*tick i := by exact_mod_cast le_of_not_ge h
    rw [Nat.cast_sub (le_of_not_ge h),abs_of_nonpos (by linarith)]
    push_cast
    ring

def Correct (w : State) :=
  0 < w.den ∧ ∃ d, Line M.V d (w.num/w.den) ∧ M.Valid b w.price d

private theorem first (i : ℕ) : Correct b M (initial b i) := by
  refine ⟨show 0 < 1000000000 by decide,_,?_,(M.other b i).mul (M.vratio b i)⟩
  simp only [initial,Nat.cast_ofNat,gap_value M]
  simpa using (Line.start M.V).step (M.t i)

private theorem next {w : State} (h : Correct b M w) (i : ℕ) :
    Correct b M (step b w i) := by
  obtain ⟨hd,d,line,valid⟩ := h
  have hd' : (0:ℝ) < w.den := by exact_mod_cast hd
  have f := M.fixed b (by omega : 0 < w.den+w.num) (by omega : 0 < 2*w.den)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    show ((w.den:ℝ)+w.num)/(2*w.den) = (1+w.num/w.den)/2 by field_simp] at f
  refine ⟨show 0 < 1000000000*w.den by positivity,_,?_,
    ((M.y b i).mul valid).add (((M.other b i).mul (M.vratio b i)).mul f)⟩
  simp only [step,Nat.cast_mul,Nat.cast_ofNat,← div_mul_div_comm,gap_value M]
  exact line.step (M.t i)

theorem valid (i : ℕ) (is : List ℕ) : M.Valid b (row b i is) 1 := by
  have run (w : State) (h : Correct b M w) : Correct b M (is.foldl (step b) w) := by
    induction is generalizing w with
    | nil => exact h
    | cons j js ih => exact ih _ (next b M h j)
  obtain ⟨_,d,line,u⟩ := run _ (first b M i)
  have r : M.Valid b (Price.inverse (ref b) 1) (rate M.V)⁻¹ := M.inverse b 1
  apply (u.mul r).mono
  rw [← div_eq_mul_inv,div_le_one (M.coeff b).pos]
  exact line.le_rate

end Tilt

/-- Local constraints and comparisons between two contacts. -/
inductive LocalRow where
  | loX (i : ℕ)
  | loY (i : ℕ)
  | hiX (i : ℕ)
  | cap (i : ℕ)
  | tail (i : ℕ)
  | point (i : ℕ)
  | contact (i j : ℕ)

namespace LocalRow

variable (b : Book)

def price : LocalRow → Price
  | .loX i => share i * IX b i
  | .loY i => rest i * IY b i
  | .hiX i => X b i
  | .cap i => support b i (N 2) (N 1) * Price.inverse (ref b) 3
  | .tail i => rest i * ratio b i * Price.inverse (ref b) 2 + Y b i ^ 2
  | .point i => support b i (N 1) (Price.direct (ref b) 0) *
      Price.inverse (ref b) 0 * Price.fixed 1 2
  | .contact i j => support b j (X b i) (Y b i)

theorem valid (M : Market) (r : LocalRow) : M.Valid b (price b r) 1 := by
  cases r with
  | loX i =>
    apply ((M.weight b i).mul (M.ix b i)).mono
    rw [← div_eq_mul_inv,div_le_one (M.t i).xp]
    exact (M.t i).px
  | loY i =>
    apply ((M.other b i).mul (M.iy b i)).mono
    rw [← div_eq_mul_inv,div_le_one (M.t i).yp]
    exact (M.t i).py
  | hiX i => exact (M.x b i).mono (M.t i).x_le
  | cap i =>
    apply (((M.two b).support (M.one b) i).mul (M.gammaInv b)).mono
    rw [← div_eq_mul_inv,div_le_one (M.gamma b).pos]
    exact Target.two M.V
  | tail i =>
    have h : M.Valid b (Price.inverse (ref b) 2) (Axial.tail M.V)⁻¹ := M.inverse b 2
    apply ((((M.other b i).mul (M.vratio b i)).mul h).add ((M.y b i).pow 2)).mono
    rw [← div_eq_mul_inv,← le_sub_iff_add_le,div_le_iff₀ (M.continuation b).pos]
    linarith only [tail_step (M.t i)]
  | point i =>
    have h : M.Valid b (Price.inverse (ref b) 0) M.q⁻¹ := M.inverse b 0
    have p : M.Valid b (Price.fixed 1 2) (1/2) := by
      simpa using M.fixed b (by decide : 0 < 1) (by decide : 0 < 2)
    apply ((((M.one b).support (M.pointCost b) i).mul h).mul p).mono
    rw [← div_eq_mul_inv]
    linarith only [(div_le_iff₀ (M.pointCost b).pos).mpr M.bound]
  | contact i j => exact ((M.x b i).support (M.y b i) j).mono (M.t i).unit.le

end LocalRow
end Shannon.Axial
