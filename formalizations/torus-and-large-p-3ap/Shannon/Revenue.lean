module

public import Shannon.Billing

@[expose] public section

/-! # Base revenue and its increase at a larger scale -/

namespace Shannon
open Set

structure Revenue where
  base : Curve
  extra : Exact

namespace Revenue

instance : Zero Revenue := ⟨⟨0,0⟩⟩
instance : Add Revenue := ⟨fun a b => ⟨a.base+b.base,a.extra+b.extra⟩⟩
instance : SMul Exact Revenue := ⟨fun k a => ⟨k • a.base,k*a.extra⟩⟩

variable (P Q : Revenue) (v s : ℝ)
noncomputable def eval := s*P.base.eval v+(s-1)*P.extra.real

@[simp] lemma eval_zero : (0:Revenue).eval v s = 0 := by
  change eval ⟨0,0⟩ v s = _; simp [eval]

@[simp] lemma eval_add : (P+Q).eval v s = P.eval v s + Q.eval v s := by
  change eval ⟨_,_⟩ v s = _
  simp only [eval,Curve.eval_add,Exact.real_add]; ring

@[simp] lemma eval_smul (a : Exact) : (a • P).eval v s = a.real * P.eval v s := by
  change eval ⟨_,_⟩ v s = _
  simp only [eval,Curve.eval_smul,Exact.real_mul]; ring

def doubled (C : Curve) : Revenue := ⟨C,C.bottom⟩

lemma eval_doubled (C : Curve) {v s} (hv : v ∈ Icc (0:ℝ) 1) (hs : 1 ≤ s) :
    (doubled C).eval v s ≤ (2*s-1)*C.eval v := by
  simp only [doubled,eval]
  linarith only [mul_le_mul_of_nonneg_left (C.lower hv) (sub_nonneg.mpr hs)]

end Revenue

namespace Patch

variable (P : Patch)
def minor := P.price - Face.const (P.err+max 0 P.cols/4)
def check := (0:Face).le P.minor
def charge (B : Row.Book) (y : Face) : Curve :=
  let R : Curve := B.γ • (B.G.bill B.L P.minor y)
  ⟨R.values,R.err+max 0 P.rows⟩

noncomputable section
variable {v u : ℝ} {B : Row.Book} {P : Patch} {y : Face}

lemma minor_le (P : Patch) (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    P.minor.eval v u ≤ P.eval v u + weight v*max 0 P.rows.real := by
  have he := mul_le_mul_of_nonneg_left (le_max_right 0 P.cols.real) (weight_pos hu)
  have hi := mul_le_mul_of_nonneg_right (weight_le u) (le_max_left 0 P.cols.real)
  simp only [minor,Face.eval_sub,Face.eval_const,Exact.real_add,Exact.real_div,
    Exact.real_max,Exact.real_lit,Nat.cast_zero,eval]
  linarith only [he,hi,mul_le_mul_of_nonneg_left (le_max_right 0 P.rows.real) (weight_pos hv)]

lemma bill (h : B.Sound) (hp : P.check) (hy : (Face.const (-1/2)).lt y)
    (hv : v ∈ Icc (0:ℝ) 1) :
    (P.charge B y).eval v ≤
      mean (fun u => P.eval v u * B.aux (y.eval v u)) := by
  have hu := mul_le_mul_of_nonneg_left (h.tests.bill (x := P.minor) hp hy hv) h.scale.1.le
  rw [← mean.mul] at hu
  let k := weight v*max 0 P.rows.real
  have hk : 0 ≤ k := mul_nonneg (weight_pos hv) (le_max_left _ _)
  have hc : Continuous (fun u => P.eval v u * B.aux (y.eval v u)) := by
    unfold Row.Book.aux; fun_prop
  have hi : (B.γ • B.G.bill B.L P.minor y : Curve).eval v ≤
      mean (fun u => P.eval v u * B.aux (y.eval v u)+k) := by
    rw [Curve.eval_smul]
    refine hu.trans (mean.mono (by fun_prop) (hc.add continuous_const) ?_)
    intro t ht
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_right (P.minor_le hv ht) (h.aux_bounds _).1).trans
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right hk (h.aux_bounds _).2)
  rw [mean.add hc continuous_const,mean.constant] at hi
  simp only [charge,Curve.eval,Exact.real_add,Exact.real_max,Exact.real_lit,Nat.cast_zero] at hi ⊢
  unfold k at hi
  linarith only [hi]

end
end Patch
end Shannon

