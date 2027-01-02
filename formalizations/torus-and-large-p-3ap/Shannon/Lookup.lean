module

public import Shannon.Exact

@[expose] public section

namespace Shannon.Table

variable (T : Table) (x : Exact)

def scaledIndex : ℕ :=
  Nat.mul (Nat.sub (Nat.add (Nat.mul 2 x.p) x.d) (Nat.mul 2 x.n)) T.n

def stride := Nat.mul 2 x.d

def slot : ℕ := min T.n (Nat.div (T.scaledIndex x) (stride x))

def offset : ℕ :=
  Nat.sub (T.scaledIndex x) (Nat.mul (T.slot x) (stride x))

noncomputable def u := (T.offset x:ℝ)/stride x

lemma width : 0 < stride x := Nat.mul_pos (by decide) x.pos
lemma width_pos : (0:ℝ) < stride x := by exact_mod_cast width x

lemma slot_le : T.slot x ≤ T.n := min_le_left _ _

lemma offset_le : T.slot x * stride x ≤ T.scaledIndex x :=
  (Nat.le_div_iff_mul_le (width x)).mp (min_le_right _ _)

lemma inside : T.spline.within (T.slot x) (T.u x) := by
  refine ⟨by unfold u; positivity,?_⟩
  rcases (T.slot_le x).eq_or_lt with h|h
  · exact .inr h
  have hc : T.scaledIndex x / stride x < T.n :=
    (min_lt_iff.mp h).resolve_left (lt_irrefl _)
  have ha : T.offset x < stride x := by
    change T.scaledIndex x - min T.n (T.scaledIndex x / stride x) * stride x < stride x
    rw [min_eq_right hc.le,← Nat.mod_eq_sub_div_mul]
    exact Nat.mod_lt _ (width x)
  exact .inl ((div_le_one (width_pos _)).mpr (Nat.cast_le.mpr ha.le))

lemma loc : T.spline.loc (T.slot x) (T.u x) = max (-0.5) x.real := by
  suffices T.u x = T.spline.index (max (-0.5) x.real)-T.slot x by
    rw [this,T.spline.loc_eq]
  rw [u,show (T.offset x:ℝ) = (T.scaledIndex x:ℝ) - T.slot x * (stride x:ℝ) by
    change (↑(T.scaledIndex x - T.slot x * stride x):ℝ) = _
    simpa using Nat.cast_sub (R := ℝ) (T.offset_le x)]
  rw [sub_div,mul_div_cancel_right₀ _ (width_pos x).ne']
  congr 1
  change ((↑((2*x.p+x.d-2*x.n)*T.n):ℝ)/↑(2*x.d)) =
    (T.n:ℝ)*(max (-0.5) x.real+1/2)
  have hd := x.dpos
  rcases le_total (2*x.n) (2*x.p+x.d) with h|h
  · have hh : -0.5 ≤ x.real := by
      have hh : 2*(x.n:ℝ) ≤ 2*x.p+x.d := by exact_mod_cast h
      rw [Exact.real,le_div_iff₀ hd]; linarith
    rw [max_eq_right hh,Exact.real]
    push_cast [Nat.cast_sub h]
    field_simp; ring
  have hh : x.real ≤ -0.5 := by
    have hh : 2*(x.p:ℝ)+x.d ≤ 2*x.n := by exact_mod_cast h
    rw [Exact.real,div_le_iff₀ hd]; linarith
  rw [max_eq_left hh,Nat.sub_eq_zero_of_le h]
  norm_num

def atValue : Exact :=
  let i := T.slot x
  let v := stride x
  let w := T.offset x
  Exact.rat (Nat.add (Nat.mul (T.w i) v) (Nat.mul (T.gap i) w))
    (Nat.mul 1000000000 v) (Nat.mul_pos (by decide) (width x))

def atArea : Exact :=
  let i := T.slot x
  let v := stride x
  let w := T.offset x
  let s := Nat.mul v v
  Exact.rat
    (Nat.add (Nat.mul (T.a i) s) (Nat.mul w
      (Nat.add (Nat.mul (T.w i) (Nat.mul 2 v)) (Nat.mul (T.gap i) w))))
    (Nat.mul (Nat.mul 2000000000 T.n) s)
    (Nat.mul_pos (Nat.mul_pos (by decide) T.pos) (Nat.mul_pos (width x) (width x)))

def atSecond : Exact :=
  let i := T.slot x
  let v := stride x
  let w := T.offset x
  let s := v*v
  Exact.rat (T.b i * s*v + w*(3*T.a i*s + w*(3*T.w i*v + T.gap i*w)))
    (6000000000*T.n*T.n*s*v)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) T.pos) T.pos)
      (Nat.mul_pos (width x) (width x))) (width x))

variable {T}

lemma Valid.atValue (h : T.Valid) :
    (T.atValue x).real = T.spline.val x.real := by
  have he : T.spline.val (max (-0.5) x.real) = T.spline.val x.real := by
    rcases le_total (-0.5) x.real with he|he
    · rw [max_eq_right he]
    rw [max_eq_left he,T.spline.left le_rfl,T.spline.left he]
  have hh := T.spline.local_value (T.slot_le x) (T.inside x)
  rw [T.loc,Spline.scaled_zero,he,h.diff] at hh
  rw [hh,Table.atValue,Exact.real_rat]
  let i := T.slot x
  change (↑(T.w i * stride x + T.gap i * T.offset x):ℝ)/↑(1000000000*stride x) =
    num (T.w i) + num (T.gap i)*T.u x
  unfold num u
  push_cast
  have hp := width_pos x
  field_simp

lemma Valid.atArea (h : T.Valid) (hx : -0.5 ≤ x.real) :
    (T.atArea x).real = T.spline.integral 1 x.real := by
  have hh := T.spline.local1 (T.slot_le x) (T.inside x)
  rw [T.loc,max_eq_right hx,h.one _ (T.slot_le x),h.diff,Spline.scaled,
    show T.spline.n = T.n by rfl,show T.spline.v (T.slot x) = num (T.w (T.slot x)) by rfl] at hh
  norm_num [Nat.factorial,num,u] at hh
  rw [Table.atArea,Exact.real_rat]
  let i := T.slot x
  change (↑(T.a i*(stride x*stride x)+T.offset x*(T.w i*(2*stride x)+T.gap i*T.offset x)):ℝ) /
    ↑(2000000000*T.n*(stride x*stride x)) = _
  dsimp only [i]
  push_cast
  have hv := width_pos x
  have hn : (0:ℝ) < T.n := T.spline.positive
  field_simp at hh ⊢
  linarith only [hh]

lemma Valid.atSecond (h : T.Valid) (hx : -0.5 ≤ x.real) :
    (T.atSecond x).real = T.spline.integral 2 x.real := by
  have hh := T.spline.local2 (T.slot_le x) (T.inside x)
  rw [T.loc,max_eq_right hx,h.one _ (T.slot_le x),h.two _ (T.slot_le x),h.diff,Spline.scaled,
    show T.spline.n = T.n by rfl,show T.spline.v (T.slot x) = num (T.w (T.slot x)) by rfl] at hh
  norm_num [Nat.factorial,num,u] at hh
  rw [Table.atSecond,Exact.real_rat]
  push_cast
  have hv := width_pos x
  have hn : (0:ℝ) < T.n := T.spline.positive
  field_simp at hh ⊢
  linarith only [hh]

end Shannon.Table
