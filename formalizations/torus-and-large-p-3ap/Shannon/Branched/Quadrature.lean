module

public import Shannon.Branched.Regularity

@[expose] public section

/-!
# Interpolation on an arbitrary subinterval

On a fraction t of one mesh step the loss is bounded by t(1-t)
times the step length and the change in supporting slope. The
changes telescope even for partial first and last cells.
-/

namespace Shannon.Probe.Bin
noncomputable section
open Set MeasureTheory intervalIntegral
variable {k : ℝ} {F : ℝ → ℝ}

def point (i : ℕ) (t : ℝ) := (i+t)/N
def error (k : ℝ) := k/(6*N^2:ℝ)

lemma Regular.interpolate (h : Regular k F) :
    ∃ d : ℕ → ℝ, (∀ i, d i ∈ Icc (0:ℝ) k) ∧ Monotone d ∧
      ∀ i t, t ∈ Icc (0:ℝ) 1 →
        (1-t)*F (point i 0)+t*F (point i 1) ≤
          F (point i t) + (t-t^2)*((d (i+1)-d i)/N) := by
  obtain ⟨g,f,hg,hf,r⟩ := h
  unfold Supports at hg
  choose s hs h using hg
  have hm : Monotone s := by
    intro x y hxy
    rcases hxy.eq_or_lt with hxy|hxy
    · exact (congrArg s hxy).le
    exact le_of_mul_le_mul_left (by linarith [h x y,h y x]) (sub_pos.mpr hxy)
  have hn := Npos
  refine ⟨fun i => s (point i 0),fun _ => hs _,fun i j hij =>
    hm (div_le_div_of_nonneg_right (by gcongr) hn.le),?_⟩
  intro i t ht
  obtain ⟨a,_,ha⟩ := hf (point i t)
  have h₀ (x) := sub_le_sub (h x (point i t)) (ha x)
  have h₁ := mul_le_mul_of_nonneg_left (h₀ (point i 0)) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (h₀ (point i 1)) ht.1
  have eq : point (i+1) 0 = point i 1 := by simp [point]
  simp only [r,eq]
  simp only [point,div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

lemma Regular.rescale (h : Regular k F) {v : ℝ} (hv : 0 ≤ v) (e : ℝ) :
    Regular (v*k) (fun x => v*(F x+e)) := by
  obtain ⟨g,f,hg,hf,r⟩ := h
  have aux {a} (ha : Supports k a) : Supports (v*k) (fun x => v*a x) := by
    intro x
    obtain ⟨s,hs,ht⟩ := ha x
    exact ⟨v*s,⟨mul_nonneg hv hs.1,mul_le_mul_of_nonneg_left hs.2 hv⟩,fun y => by
      linarith [mul_le_mul_of_nonneg_left (ht y) hv]⟩
  exact ⟨_,_,aux (hg.shift e),aux hf,fun x => by simp only [r]; ring⟩

def sumTo (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => sumTo f i + (f i+f (i+1))

def primitive (f : ℕ → ℝ) (i : ℕ) (t : ℝ) :=
  (sumTo f i + (t*(2-t)*f i+t^2*f (i+1))) / (2*N)

lemma primitive_one (f i) : primitive f i 1 = primitive f (i+1) 0 := by
  norm_num [primitive,sumTo]

lemma point_one (i : ℕ) : point i 1 = point (i+1) 0 := by simp [point]

lemma line_int (f : ℕ → ℝ) (i l u) :
    (∫ t in l..u, ((1-t)*f i + t*f (i+1))) =
      N*(primitive f i u - primitive f i l) := by
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.sub intervalIntegrable_id).mul_const _)
      (intervalIntegrable_id.mul_const _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  have hn := Npos
  unfold primitive
  field_simp
  ring

lemma price_error {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) (h : l ≤ u) :
    (∫ t in l..u, t-t^2) ≤ 1/6 := by
  have hi := intervalIntegrable_id.sub (intervalIntegrable_pow (μ := volume) (a:=0) (b:=1) 2)
  have hh := integral_mono_interval hl h hu (f := fun t => t-t^2)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
      simp only [Pi.zero_apply]; nlinarith [ht.1,ht.2]) hi
  apply hh.trans
  rw [intervalIntegral.integral_sub intervalIntegrable_id (intervalIntegrable_pow 2),integral_id,
    integral_pow]
  norm_num

def Cell (d f : ℕ → ℝ) (F : ℝ → ℝ) (i : ℕ) :=
  ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
  primitive f i u - primitive f i l ≤
    (∫ x in point i l..point i u, F x) + (error (d (i+1))-error (d i))

lemma Regular.cells {f : ℕ → ℝ} {n : ℕ} (h : Regular k F) (hm : Monotone F)
    (hf : ∀ i ≤ n, f i ≤ F (point i 0)) :
    ∃ d : ℕ → ℝ, (∀ i, d i ∈ Icc (0:ℝ) k) ∧ ∀ i < n, Cell d f F i := by
  obtain ⟨d,hd,ha,hb⟩ := h.interpolate
  refine ⟨d,hd,fun i hi l u hl hlu hu => ?_⟩
  have hn := Npos
  let z := (d (i+1)-d i)/N
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (ha (Nat.le_succ i))) hn.le
  have hp : Monotone (fun t => F (point i t)) := fun _ _ h' =>
    hm (div_le_div_of_nonneg_right (by linarith) hn.le)
  have he : Mesh.LocalInt (fun t => (t-t^2)*z) := fun _ _ =>
    (intervalIntegrable_id.sub (intervalIntegrable_pow 2)).mul_const _
  have ht := integral_mono_on_of_le_Ioo (μ := volume) hlu
    ((((intervalIntegrable_const (c := (1:ℝ))).sub intervalIntegrable_id).mul_const (f i)).add
      (intervalIntegrable_id.mul_const (f (i+1)))) (hp.intervalIntegrable.add (he _ _))
    (fun t ht => by
      have h₀ := hl.trans ht.1.le
      have h₁ := ht.2.le.trans hu
      refine le_trans ?_ (hb i t ⟨h₀,h₁⟩)
      exact add_le_add (mul_le_mul_of_nonneg_left (hf _ hi.le) (sub_nonneg.mpr h₁))
        (mul_le_mul_of_nonneg_left (by rw [point_one]; exact hf _ hi) h₀))
  rw [line_int,intervalIntegral.integral_add hp.intervalIntegrable (he _ _),
    intervalIntegral.integral_mul_const] at ht
  have eq : (∫ t in l..u, F (point i t)) = N*(∫ t in point i l..point i u, F t) := by
    unfold point
    rw [integral_comp_add_left (fun t : ℝ => F (t/N)),integral_comp_div F hn.ne',smul_eq_mul]
  rw [eq] at ht
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,show (N:ℝ)*(error (d (i+1))-error (d i)) = 1/6*z by
    unfold error z; field_simp]
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (price_error hl hu hlu) hz))

lemma Regular.between {f : ℕ → ℝ} {i j n : ℕ} {l u : ℝ}
    (h : Regular k F) (hm : Monotone F) (hf : ∀ i ≤ n, f i ≤ F (point i 0))
    (hl : l ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hij : i ≤ j) (heq : i = j → l ≤ u) (hmax : j ≤ n) (hend : j = n → u = 0) :
    primitive f j u - primitive f i l ≤ (∫ x in point i l..point j u, F x) + error k := by
  obtain ⟨d,hd,hc⟩ := h.cells hm hf
  have he (a b) : error (d a)-error (d b) ≤ error k := by
    rw [error,error,error,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(hd a).2,(hd b).1]) (by positivity)
  have add (a b c : ℝ) : (∫ x in a..b, F x) + (∫ x in b..c, F x) = ∫ x in a..c, F x :=
    integral_add_adjacent_intervals hm.intervalIntegrable hm.intervalIntegrable
  rcases hij.eq_or_lt with rfl|hij
  · rcases hmax.eq_or_lt with hq|hq
    · have h₁ := hend hq
      have h₂ : l = u := le_antisymm (heq rfl) (h₁ ▸ hl.1)
      rw [h₂,sub_self,integral_same,zero_add]
      simpa using he 0 0
    exact (hc i hq l u hl.1 (heq rfl) hu.2).trans (add_le_add le_rfl (he ..))
  have part (p : ℕ) (hp : i < p) (hp' : p ≤ n) :
      primitive f p 0 - primitive f i l ≤
        (∫ x in point i l..point p 0, F x) + (error (d p)-error (d i)) := by
    induction p, hp using Nat.le_induction with
    | base =>
      simpa only [primitive_one,point_one] using hc i hp' l 1 hl.1 hl.2 le_rfl
    | succ p hp ih =>
      have hh := hc p hp' 0 1 le_rfl zero_le_one le_rfl
      rw [point_one,primitive_one] at hh
      linarith only [hh,ih (by omega),add (point i l) (point p 0) (point (p+1) 0)]
  have hj := part j hij hmax
  rcases hmax.eq_or_lt with hq|hq
  · rw [hend hq]
    exact hj.trans (add_le_add le_rfl (he ..))
  linarith only [hj,hc j hq 0 u le_rfl hu.1 hu.2,he (j+1) i,
    add (point i l) (point j 0) (point j u)]

end
end Shannon.Probe.Bin

