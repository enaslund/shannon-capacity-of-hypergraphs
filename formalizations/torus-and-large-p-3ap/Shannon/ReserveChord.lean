module

public import Shannon.ReserveRate

@[expose] public section

namespace Shannon
noncomputable section
open Set Finset

def knot (n i : ℕ) := (i:ℝ)/n-1/2

lemma knot_step {n} (hn : 0 < n) : StrictMono (knot n) := by
  intro i j hi
  unfold knot; gcongr

lemma knot_left (n i) : -0.5 ≤ knot n i := by
  unfold knot; linarith [show 0 ≤ (i:ℝ)/n by positivity]

namespace Row.Plane.Ledger

variable {v x y : ℝ} {p b : Bool} {T : Ledger}

/-- At the knot immediately to the left of the kink we already
subtract the full deduction. -/
def lo (b : Bool) (i : ℕ) :=
  if b || 135 ≤ i then 100000000 else 4198225*i-467629000

def start (i : ℕ) := 416323000+4198225*i

lemma start_eq (hn : T.n = 1000) (i) : point (start i) = T.origin (knot 400 i) := by
  norm_num [point,start,origin,knot,hn]
  ring

lemma lo_ge (b : Bool) (i : ℕ) : (0:ℝ) ≤ point (lo b i) := by
  unfold point; positivity

lemma floor_bound (hn : T.n = 1000) (hv : v ∈ Icc (0:ℝ) 1) (b i) :
    T.floor b (blend v (knot 400 i) (knot 400 (i+1))) ≤
      blend v (point (lo b i)) (point (lo b (i+1))) := by
  have he (j) (hj : j ≤ 135) :
      (1.466016+1.67929*knot 400 j - 1.094) ≤ point (lo false j) := by
    rcases hj.eq_or_lt with rfl|h
    · norm_num [point,knot,lo]
    simp only [lo,Bool.false_or,decide_eq_true_eq,ite_eq_right (not_le.mpr h),point]
    have hm : ((4198225*j:ℕ):ℝ)-(467629000:ℕ) ≤ ↑(4198225*j-467629000) := by
      rw [sub_le_iff_le_add,← Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)
    push_cast at hm
    unfold knot; push_cast
    linarith only [hm]
  cases b
  · by_cases h : i < 135
    · rw [floor,ite_eq_right Bool.false_ne_true,upper,ite_eq_right (by omega)]
      apply min_le_of_right_le
      have hl := blend_le hv (he i (by omega)) (he (i+1) (by omega))
      unfold blend at *
      linarith only [hl]
    simp only [floor,lo,Bool.false_or,decide_eq_true_eq,ite_eq_right Bool.false_ne_true,
      ite_eq_left (not_lt.mp h),ite_eq_left (show 135 ≤ i+1 by omega),blend_same]
    exact min_le_of_left_le (by norm_num [point])
  norm_num [floor,lo,point]

lemma bill_le (hn : T.n = 1000) (hv : v ∈ Icc (0:ℝ) 1) (b i) :
    bill b (T.floor b (blend v (knot 400 i) (knot 400 (i+1)))) ≤
      blend v (bill b (point (lo b i))) (bill b (point (lo b (i+1)))) := by
  set x := point (lo b i)
  set y := point (lo b (i+1))
  set r := blend v (knot 400 i) (knot 400 (i+1))
  have hc : 0 ≤ 1+overlap b := by unfold overlap; split <;> norm_num
  have hm : square 0 (T.floor b r) ≤ square 0 (blend v x y) := by
    unfold square hinge
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (by simpa [r,x,y] using floor_bound hn hv b i)) 2
  have hh := mul_le_mul_of_nonneg_left
    (hm.trans (sub_nonneg.mp (square_defect hv x y 0))) hc
  unfold bill blend at *
  linarith only [hh]

lemma Valid.total (h : T.Valid) :
    ∑ i ∈ range (T.n+1), (T.W i-T.W (i+1)) = 1 := by
  rw [sum_range_sub']
  norm_num [W,h.first,h.last]

lemma Valid.dec (h : T.Valid) {i : ℕ} (hi : i ≤ T.n) : 0 ≤ T.W i-T.W (i+1) := by
  rw [sub_nonneg,W,W]; gcongr; exact (h.row _ hi).1

lemma Valid.utility_loss (h : T.Valid) (hv : v ∈ Icc (0:ℝ) 1) (p b i) :
    defect v (knot 400 i) (knot 400 (i+1)) (T.utility p b) ≤ 0.00000752 := by
  let x := knot 400 i
  let y := knot 400 (i+1)
  let f (j) (z : ℝ) := curve (bonus p) (T.stage z j)
  have hv' (j) : defect v x y (f j) ≤ 0.00000752 := by
    have hl := curve_loss (s := bonus p) (by cases p <;> norm_num [bonus]) hv
      (T.stage x j) (T.stage y j)
    unfold defect at *
    have he : T.stage (blend v x y) j = blend v (T.stage x j) (T.stage y j) := by
      unfold stage origin blend; ring
    unfold f
    rw [he]
    apply hl.trans
    have hm := spread_le v (T.stage x j) (T.stage y j)
    rw [show T.stage x j - T.stage y j = -0.004198225 by
      unfold stage origin x y knot; push_cast; ring] at hm
    linarith
  have hz : (∑ j ∈ range (T.n+1), (T.W j-T.W (j+1))*defect v x y (f j)) ≤
      ∑ j ∈ range (T.n+1), (T.W j-T.W (j+1))*0.00000752 :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hv' j) (h.dec
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [← sum_mul,h.total,one_mul] at hz
  simp only [defect,blend,f,x,y,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (T.W _ - T.W _) (1-v),mul_left_comm (T.W _ - T.W _) v,
    ← Finset.mul_sum] at hz
  unfold defect blend utility
  linarith only [hz]

def approves (T : Ledger) (p b : Bool) (f : ℕ → ℕ) :=
  scan (fun i => T.accept p b (start i) (lo b i) (f i + 5100)) 401

variable [regime : Policy] {V : Prices} {H : Family} {f : ℕ → ℕ}

theorem Funded.chord (F : Funded V T p b H) (h : T.Valid) (hn : T.n = 1000)
    (ha : T.approves p b f = true) {i} (hi : i < 400) (hv : v ∈ Icc (0:ℝ) 1) :
    blend v (point (f i)) (point (f (i+1))) ≤
      testPrice V H b (blend v (knot 400 i) (knot 400 (i+1))) := by
  have hr (j) (hj : j ≤ 400) :
      factor p * point (f j) + 0.00000752 ≤
        T.utility p b (knot 400 j) - bill b (point (lo b j)) := by
    have hh := h.paid ((scan_iff.mp ha) j (Nat.lt_succ_of_le hj))
    have eq (r) : pos (start j) r = T.stage (knot 400 j) r := by
      rw [stage,← start_eq hn,pos,point]; ring
    rw [show point (f j+5100) = point (f j) + 0.0000051 by unfold point; push_cast; ring] at hh
    unfold utility bill square hinge
    rw [sub_zero,max_eq_right (lo_ge _ _)]
    simp only [mean,eq] at hh
    linarith only [hh,factor_gt p]
  have hl := blend_le hv (hr i hi.le) (hr (i+1) hi)
  have hu := h.utility_loss hv p b i
  have hd := bill_le hn hv b i
  have he := F (blend v (knot 400 i) (knot 400 (i+1)))
    (by simpa using blend_le hv (knot_left 400 i) (knot_left 400 (i+1)))
  apply le_of_mul_le_mul_left _ (show 0 < factor p by linarith [factor_gt p])
  unfold defect at hu
  unfold blend at *
  linarith only [hl,hu,hd,he]

end Row.Plane.Ledger
end
end Shannon
