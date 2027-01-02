module

public import Shannon.Branched.Adjustment

@[expose] public section

/-!
# A simultaneous inequality for all choices of the prices

Use a positive free parameter y. Changing it to y·u/u₀ absorbs a
division by an unknown price u while adding the constant field to
the field for u. This uses log(u/u₀) ≤ u/u₀ - 1.
-/

namespace Shannon.Probe.Bin
noncomputable section
open Real

def cut : ℕ → ℕ
  | 2 => 936820
  | 3 => 1179680
  | 4 => 1470730
  | 5 => 1625630
  | _ => 1930000

def pivot : ℕ → ℕ
  | 2 => 10150050
  | 3 => 10206070
  | 4 => 10256020
  | _ => 10323780

def Row.good (r : Row) := r.valid ∧ 2 ≤ r.col ∧ r.col < 6 ∧
  r.lo = cut r.col ∧ r.hi = cut (r.col+1) ∧ r.u = pivot r.col ∧ 0 < r.u

variable [regime : Policy] (V : Prices)

def rate (j) := price V (num (cut j)) (num (cut (j+1)))

def ratio (j) := if j = 1 then (2+saved V)/2.125 else rate V j / num (pivot j)

def weight (y : ℝ) (j : ℕ) := if j = 0 then 1-log y else 1-ratio V j

def factor (d : ℕ) (y : ℝ) := d*D*(2.125/((2+saved V)*y))

omit regime in
lemma reciprocal {y : ℝ} (hy : 0 < y) : 1 - log y ≤ 1/y := by
  have h := log_le_sub_one_of_pos (one_div_pos.mpr hy)
  rw [log_div one_ne_zero hy.ne',log_one] at h
  linarith

lemma wt01 {y : ℝ} (hy : 0 < y) :
    weight V y 0 + weight V y 1 ≤ 2.125/((2+saved V)*y) := by
  have h := saved_nonneg V
  have hv : 0 < (2+saved V)/2.125 := by positivity
  have hp := reciprocal (mul_pos hv hy)
  rw [log_mul hv.ne' hy.ne',show 1 / ((2+saved V)/2.125*y) =
    2.125/((2+saved V)*y) by field_simp] at hp
  simp only [weight,ite_true,one_ne_zero,ite_false,ratio]
  linarith only [hp,log_le_sub_one_of_pos hv]

variable {V} {r : Row} {y : ℝ}

lemma Row.ratio_eq (hr : r.good) : ratio V r.col = r.rate V/num r.u := by
  obtain ⟨_,hc,_,ha,hb,hu,_⟩ := hr
  simp only [ratio,ite_eq_right (show r.col ≠ 1 by omega),Bin.rate,Row.rate,L,H,ha,hb,hu]

lemma Row.pos (hr : r.good) : 0 < ratio V r.col := by
  have hp := (rate_bounds V hr.1.1).1
  have hu := hr.2.2.2.2.2.2
  have hd := Dpos
  rw [ratio_eq hr]
  exact div_pos (zero_lt_one.trans_le hp) (by unfold num; positivity)

lemma shift (hr : r.good) (hy : 0 < y) (f : ℕ → ℕ) :
    form (weight V y) (fun j => f j + if r.col == j then f 0 else 0) ≤
      form (weight V (y*ratio V r.col)) f := by
  have hv : 0 < ratio V r.col := Row.pos hr
  have hc := hr.2.1
  have h : weight V y 0 + weight V y r.col ≤ weight V (y*ratio V r.col) 0 := by
    simp only [weight,ite_true,ite_eq_right (show r.col ≠ 0 by omega),log_mul hy.ne' hv.ne']
    linarith [log_le_sub_one_of_pos hv]
  have he : weight V y 0 * f 0 + weight V y r.col * f 0 ≤
      weight V (y*ratio V r.col) 0 * f 0 := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have ht := hr.2.2.1
  rw [form_add,show form (weight V y) (fun j => if r.col == j then f 0 else 0) =
      weight V y r.col * f 0 by
    simp [form,apply_ite,Finset.sum_ite_eq,ht]]
  norm_num [form,Finset.sum_range_succ,weight] at he ⊢
  linarith only [he]

omit regime in
lemma force_eq (f : ℕ → ℕ) (i) : force f i = f i := by cases i <;> rfl

lemma Row.factor_eq (hr : r.good) (hy : 0 < y) (m L) :
    4*r.a*D*N*factor V L.den (y*ratio V r.col) =
      factor V (r.next m L).den y / r.rate V := by
  have hv := saved_nonneg V
  have hp := (rate_bounds V hr.1.1).1
  have hu := hr.2.2.2.2.2.2
  have hd := Dpos
  have hx : 0 < r.rate V := zero_lt_one.trans_le hp
  rw [ratio_eq hr]
  simp only [factor,next,num,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma Row.advance (hr : r.good) (hy : 0 < y) {m : Bool} (i : ℕ)
    {F : ℝ → ℝ} {k e} (hf : Bounded F)
    (hk : Regular k F) (he : 0 ≤ e) {L : Acc}
    (h : ∀ z, 0 < z → ∀ j ≤ size m,
      nodes (weight V z) L.value j ≤ factor V L.den z*(F (Bin.point j 0)+e)) :
    nodes (weight V y) (r.next m L).value i ≤ factor V (r.next m L).den y*
      (r.nextReal V m (clip m F) (Bin.point i 0) + (r.stretch m*e + 2*r.scale*error k)) := by
  let z := y*ratio V r.col
  have hz : 0 < z := mul_pos hy (Row.pos hr)
  have hc := saved_nonneg V
  have hv : 0 ≤ factor V L.den z := by unfold factor; positivity
  have hp : 0 ≤ factor V (r.next m L).den y := by unfold factor; positivity
  have h₀ : weight V z 0 ≤ 1/z := reciprocal hz
  have hx := base_bound (m := m) (i := i) hr.1 (weight V z) L (saved V) z hz hc h₀ (wt01 V hz)
  have hb := bound (i := i) hr.1 hf hk hv he (h z hz) (saved V)
  simp only [nodes,next,force_eq]
  apply (shift (V := V) hr hy (fun j => r.base m L j i)).trans
  apply hx.trans
  apply hb.trans
  unfold nextReal
  rw [show 4*(r.a:ℝ)*D*N*factor V L.den z = _ from factor_eq hr hy m L,
    div_mul_eq_mul_div,mul_div_assoc,add_div]
  have hs : 0 ≤ r.stretch m := by unfold stretch num; split <;> positivity
  have hk' : 0 ≤ k := by
    obtain ⟨_,_,a,_⟩ := hk
    obtain ⟨_,b,_⟩ := a 0
    exact b.1.trans b.2
  have hs' := (params hr.1.1).2.2.2.2
  have ht : 0 ≤ r.stretch m*e+2*r.scale*error k := by unfold error; positivity
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_self ht
    (rate_bounds V hr.1.1).1)) hp

end
end Shannon.Probe.Bin
