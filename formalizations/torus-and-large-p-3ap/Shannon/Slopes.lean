module

public import Shannon.Spline

@[expose] public section

/-! # From differences of successive entries to estimates at real inputs -/

namespace Shannon.Spline
noncomputable section
open Set Finset

variable {M K x y v : ℝ} {f : Spline}

def Steepness (f : Spline) (M : ℝ) := ∀ i < f.n, f.rise i * f.n ≤ M

lemma Steepness.inside (h : f.Steepness M) (hx : x ∈ Icc (-0.5:ℝ) 0.5)
    (hy : y ∈ Icc (-0.5:ℝ) 0.5) (he : x ≤ y) : f.val y - f.val x ≤ M*(y-x) := by
  let g : Spline := ⟨f.n,f.pos,fun i => M*knot f.n i-f.v i⟩
  have hh : g.Increasing := by
    intro i hi
    change 0 ≤ M*knot f.n (i+1)-f.v (i+1)-(M*knot f.n i-f.v i)
    have hv := h i hi
    unfold rise at hv
    unfold knot; push_cast
    have hpos := f.positive
    field_simp
    linarith
  have hc (t) (ht : t ∈ Icc (-0.5:ℝ) 0.5) : g.val t = M*t-f.val t := by
    obtain ⟨i,hi,u,hu,rfl⟩ := f.segment ht
    rw [f.piece hi hu,g.piece (i:=i) hi hu]
    unfold blend
    simp only [g]; ring
  have hb := hh.mono he
  rw [hc x hx,hc y hy] at hb
  linarith

lemma Steepness.le (h : f.Steepness M) (hm : 0 ≤ M) (he : x ≤ y) :
    f.val y-f.val x ≤ M*(y-x) := by
  let cap (t : ℝ) := max (-0.5) (min 0.5 t)
  have hc (t) : cap t ∈ Icc (-0.5:ℝ) 0.5 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hm' : cap x ≤ cap y := max_le_max le_rfl (min_le_min le_rfl he)
  have hv (t) : f.val (cap t) = f.val t := by
    rcases le_total 0.5 t with ht|ht
    · unfold cap; rw [min_eq_left ht,max_eq_right (by norm_num),f.right le_rfl,f.right ht]
    unfold cap; rw [min_eq_right ht]
    rcases le_total (-0.5) t with a|a
    · rw [max_eq_right a]
    rw [max_eq_left a,f.left le_rfl,f.left a]
  rw [← hv y,← hv x]
  apply (h.inside (hc _) (hc _) hm').trans
  apply mul_le_mul_of_nonneg_left _ hm
  simp only [cap,max_def,min_def]; split_ifs <;> linarith

def Curvature (f : Spline) (K : ℝ) :=
  ∀ i, i+1 < f.n → (f.rise (i+1)-f.rise i)*f.n^2 ≤ 2*K

def level (f : Spline) (K : ℝ) (i : ℕ) := f.v i-K*(knot f.n i)^2
def grad (f : Spline) (K : ℝ) (i : ℕ) := f.level K (i+1)-f.level K i
def line (f : Spline) (K : ℝ) (i : ℕ) (x : ℝ) :=
  f.level K i + f.grad K i * (f.index x-i)
def tolerance (f : Spline) (K : ℝ) := K/(4*f.n^2)

variable {i j : ℕ}

lemma Curvature.slope (h : f.Curvature K) (hi : i ≤ j) (hj : j < f.n) :
    f.grad K j ≤ f.grad K i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    apply le_trans _ (ih (by omega))
    have hh := h j hj
    unfold rise at hh
    unfold grad level knot
    push_cast
    have hpos := f.positive
    field_simp
    linarith

lemma Curvature.support (h : f.Curvature K) (hi : i < f.n) (hj : j ≤ f.n) :
    f.level K j ≤ f.line K i (knot f.n j) := by
  rw [line,idx_knot]
  rcases le_total i j with he|he
  · induction j,he using Nat.le_induction with
    | base => simp
    | succ j hj' ih =>
      have hh := h.slope hj' (Nat.lt_of_succ_le hj)
      unfold grad at *
      push_cast
      linarith [ih (by omega)]
  induction he using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj' ih =>
    have hh := h.slope hj'.le hi
    unfold grad at *
    specialize ih (by omega)
    push_cast at ih
    linarith

lemma Curvature.above (h : f.Curvature K) (hk : 0 ≤ K) (hi : i < f.n)
    (hx : x ∈ Icc (-0.5:ℝ) 0.5) :
    f.val x ≤ f.line K i x + K*x^2 + f.tolerance K := by
  obtain ⟨j,hj,u,hu,rfl⟩ := f.segment hx
  have ht := blend_le hu (h.support hi hj.le) (h.support hi hj)
  rw [show blend u (f.line K i (knot f.n j)) (f.line K i (knot f.n (j+1))) =
    f.line K i (blend u (knot f.n j) (knot f.n (j+1))) by
      unfold line; rw [idx_blend]; unfold blend; ring] at ht
  have hs : spread u (knot f.n j) (knot f.n (j+1)) ≤ 1/(4*f.n^2) := by
    refine (spread_le _ _ _).trans ?_
    unfold knot; push_cast
    have hpos := f.positive
    field_simp
    exact le_of_eq (by ring)
  have he := blend_square u (knot f.n j) (knot f.n (j+1))
  rw [f.piece hj hu,tolerance]
  unfold level blend at ht
  unfold blend at *
  rw [div_eq_mul_one_div K]
  linarith only [ht,congrArg (K*·) he,mul_le_mul_of_nonneg_left hs hk]

lemma below_line (f : Spline) (hk : 0 ≤ K) {u} (hu : u ∈ Icc (0:ℝ) 1) (hi : i < f.n) :
    f.line K i (blend u (knot f.n i) (knot f.n (i+1))) +
      K*(blend u (knot f.n i) (knot f.n (i+1)))^2 ≤
        f.val (blend u (knot f.n i) (knot f.n (i+1))) := by
  rw [f.piece hi hu,line,idx_part,grad,level,level]
  have h := blend_square u (knot f.n i) (knot f.n (i+1))
  unfold blend at *
  linarith only [congrArg (K*·) h,mul_nonneg hk (spread_pos hu (knot f.n i) (knot f.n (i+1)))]

lemma Curvature.inner (h : f.Curvature K) (hk : 0 ≤ K) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-0.5:ℝ) 0.5) (hy : y ∈ Icc (-0.5:ℝ) 0.5) :
    defect v x y f.val ≤ K*spread v x y + f.tolerance K := by
  have hm : blend v x y ∈ Icc (-0.5:ℝ) 0.5 :=
    ⟨by simpa using blend_le hv hx.1 hy.1,by simpa using blend_le hv hx.2 hy.2⟩
  obtain ⟨i,hi,u,hu,he⟩ := f.segment hm
  have ha := blend_le hv (h.above hk hi hx) (h.above hk hi hy)
  have hb := f.below_line hk hu hi
  rw [← he] at hb
  unfold defect
  unfold line at *
  rw [idx_blend] at hb
  have hh := blend_square v x y
  unfold blend at *
  linarith only [ha,hb,congrArg (K*·) hh]

lemma Curvature.bound (h : f.Curvature K) (hf : f.Increasing) (hk : 0 ≤ K)
    (hv : v ∈ Icc (0:ℝ) 1) (hx : -0.5 ≤ x) (hy : -0.5 ≤ y) :
    defect v x y f.val ≤ K*spread v x y + f.tolerance K := by
  let cap (t : ℝ) := min 0.5 t
  have he (t) : f.val (cap t) = f.val t := by
    unfold cap; rcases le_total 0.5 t with h|h
    · rw [min_eq_left h,f.right le_rfl,f.right h]
    rw [min_eq_right h]
  have hb := h.inner hk hv (x := cap x) (y := cap y)
    ⟨le_min (by norm_num) hx,min_le_left _ _⟩ ⟨le_min (by norm_num) hy,min_le_left _ _⟩
  apply le_trans _ (hb.trans _)
  · rw [defect,defect,he,he]
    exact sub_le_sub_left (hf.mono (blend_le hv (min_le_right _ _) (min_le_right _ _))) _
  gcongr
  unfold spread
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))
  rw [sq_le_sq]
  unfold cap; simp only [min_def]; split_ifs <;> simp only [abs_le] <;>
    constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

end
end Shannon.Spline
