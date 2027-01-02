module

public import Shannon.Parameters

@[expose] public section

/-!
# A uniform approximation to the first primitive

On each spline segment the true primitive is quadratic. Computing
the Bernstein coefficients of the difference gives a uniform error
bound, also between the knots.
-/

namespace Shannon
open Set

def Approximation.test (f : Exact → Exact) (δ : Exact) :=
  scan (fun i =>
    let v := Bernstein.weight f i
    Exact.le (-1200*δ) v && Exact.le v (1200*δ)) 6

theorem Approximation.bound {v : Exact → Exact} {g : ℝ → ℝ}
    (h : Deg 5 g) (he : ∀ t, (v t).real = g t.real) {δ}
    (hc : test v δ = true) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    g t ∈ Icc (-δ.real) δ.real := by
  have hx (i) (hi : i < 6) := scan_iff.mp hc i hi
  simp only [Bool.and_eq_true,Exact.le_iff,Exact.real_mul,Exact.real_neg,Exact.real_lit] at hx
  have hh (i) (hi : i < 6) : -1200*δ.real ≤ Bernstein.W g i ∧ Bernstein.W g i ≤ 1200*δ.real := by
    rw [← Bernstein.real_weight he hi]
    norm_num at hx
    simpa using hx i hi
  have lo : 0 ≤ g t - -δ.real := by
    apply Bernstein.nonneg (h.sub (Deg.const _)) _ ht
    intro i hi
    have hi' := (hh i hi).1
    interval_cases i <;> simp only [Bernstein.W] at * <;> linarith only [hi']
  have top : 0 ≤ δ.real-g t := by
    apply Bernstein.nonneg ((Deg.const _).sub h) _ ht
    intro i hi
    have hi' := (hh i hi).2
    interval_cases i <;> simp only [Bernstein.W] at * <;> linarith only [hi']
  exact ⟨sub_nonneg.mp lo,sub_nonneg.mp top⟩

namespace Table
variable (T : Table) (i : ℕ) (u : Exact)

def grid := Exact.rat i T.n T.pos-1/2

def partialArea := (Exact.billionths (T.a i)+
    2*Exact.billionths (T.w i)*u+Exact.billionths (T.gap i)*u^2)/
      (2*Exact.natural T.n)

@[simp] lemma real_grid : (T.grid i).real = knot T.n i := by simp [grid,knot]

end Table

structure Approximation where
  a : Exact
  b : Exact
  c : Exact
  d : Exact
  e : Exact
  δ : Exact

namespace Approximation

variable (Q : Approximation) (T : Table)

def sample (x : Exact) :=
  let y := 5*x+1
  Q.a+y*(Q.b+y*(Q.c+y*(Q.d+y*Q.e)))

noncomputable def val (x : ℝ) :=
  let y := 5*x+1
  Q.a.real+y*(Q.b.real+y*(Q.c.real+y*(Q.d.real+y*Q.e.real)))

@[simp] lemma real_sample (x : Exact) : (Q.sample x).real = Q.val x.real := by
  simp [sample,val]

lemma deg {w : ℝ → ℝ} (h : Deg 1 w) : Deg 5 (fun t => Q.val (w t)) := by
  have a := (h.scale 5).add (Deg.const 1)
  let v := a.times Q.e.real
  exact (Deg.add (Deg.const _) (a.mul (Deg.add (Deg.const _) (a.mul
    (Deg.add (Deg.const _) (a.mul (Deg.add (Deg.const _) v))))))).next

def check (l r : Exact) := scan (fun i =>
  Exact.le (T.grid (i+1)) l || Exact.le r (T.grid i) ||
  test (fun u => T.partialArea i u - Q.sample (Exact.mix u (T.grid i) (T.grid (i+1)))) Q.δ) T.n

noncomputable def error (i : ℕ) (u : ℝ) :=
  (Table.num (T.a i)+2*Table.num (T.w i)*u+Table.num (T.gap i)*u^2)/(2*T.n)-
    Q.val (blend u (knot T.n i) (knot T.n (i+1)))

lemma error_eq (i) (u : Exact) :
    (T.partialArea i u - Q.sample (Exact.mix u (T.grid i) (T.grid (i+1)))).real =
      Q.error T i u.real := by
  simp [Table.partialArea,error]

lemma error_deg (i) : Deg 5 (Q.error T i) := by
  have id : Deg 1 (fun x => x) := ⟨0,_,Deg.const 1,by simp⟩
  unfold error
  simp only [pow_two]
  exact Deg.sub (Deg.div ((Deg.add (Deg.const _)
    (id.scale _)).next.add ((id.mul id).scale _) |>.mono (by decide : 1+1 ≤ 5)) _) (Q.deg (.segment _ _))

variable {T Q l r}
theorem proved (ht : T.Valid) (hc : Q.check T l r = true)
    {x} (hx : x ∈ Ioo l.real r.real) (hx' : x ∈ Icc (-0.5:ℝ) 0.5) :
    T.spline.integral 1 x - Q.val x ∈ Icc (-Q.δ.real) Q.δ.real := by
  obtain ⟨i,hi,u,hu,rfl⟩ := T.spline.segment hx'
  have he := scan_iff.mp hc i hi
  simp only [Bool.or_eq_true,Exact.le_iff,Table.real_grid] at he
  have hh := blend_bounds hu (knot_step T.pos (Nat.lt_succ_self i)).le
  have hj := he.resolve_left (not_or.mpr ⟨(hx.1.trans_le hh.2).not_ge,(hh.1.trans_lt hx.2).not_ge⟩)
  have hm := bound (Q.error_deg T i) (Q.error_eq T i) hj hu
  have h := T.spline.local1 (i := i) hi.le ⟨hu.1,.inl hu.2⟩
  rw [T.spline.loc_blend,ht.one _ hi.le,ht.diff,Spline.scaled,Nat.factorial_succ,
    show T.spline.n = T.n by rfl,show T.spline.v i = Table.num (T.w i) by rfl] at h
  norm_num at h
  have hn : (0:ℝ) < T.n := T.spline.positive
  rw [error,← h,mul_div_cancel_left₀ _ (by positivity : 2*(T.n:ℝ) ≠ 0)] at hm
  exact hm

end Approximation
end Shannon
