module

public import Shannon.Branched.Fields

@[expose] public section

/-! # Integrating a clipped payment on one window -/

namespace Shannon.Probe.Bin
noncomputable section
open Set MeasureTheory intervalIntegral

lemma clipped_area {F : ℝ → ℝ} (hf : Bounded F) (m : Bool) (x : ℝ) :
    area (clip m F) x = area F (min (len m) (max 0 x)) + max 0 (max 0 x-len m) := by
  have hl : 0 < (len m:ℝ) := by cases m <;> norm_num [len]
  have hi := (hf.clip_bound m).1
  unfold area
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,min_eq_right hl.le,max_eq_left (by linarith),integral_same,integral_symm,
      integral_congr_Ioo_of_le (g := fun _ => 0) hx (fun t ht => by
        simp only [clip,ite_eq_right (not_lt.mpr ht.2.le)]),intervalIntegral.integral_zero]
    ring
  rw [max_eq_right hx]
  have hb {t} (hp : 0 ≤ t) (ht : t ≤ len m) :
      (∫ z in (0:ℝ)..t, clip m F z) = ∫ z in (0:ℝ)..t, F z :=
    integral_congr_Ioo_of_le hp (fun _ hz => by
      simp only [clip,ite_eq_left hz.1,ite_eq_right (not_lt.mpr (hz.2.le.trans ht))])
  rcases le_total x (len m) with ha|ha
  · rw [min_eq_right ha,max_eq_left (by linarith),add_zero,hb hx ha]
  rw [min_eq_left ha,max_eq_right (by linarith),← integral_add_adjacent_intervals
    (hi.intervalIntegrable (b := len m)) hi.intervalIntegrable,hb hl.le le_rfl,
    integral_congr_Ioo_of_le (a := len m) (g := fun _ => 1) ha (fun t ht => by
      simp only [clip,ite_eq_left (hl.trans ht.1),ite_eq_left ht.1]),
    intervalIntegral.integral_const,smul_eq_mul,mul_one]

lemma cast_diff (i j : ℕ) : (↑(i-j) : ℝ) = max 0 ((i:ℝ)-j) := by
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]

lemma size_real (m : Bool) : (size m:ℝ) = len m * N := by cases m <;> simp [size,len]

namespace Row

variable {r : Row} {m : Bool} {i : ℕ}

lemma t_anti (r : Row) (m i) : Antitone (r.t m i) := by
  intro s t h
  cases m <;> simp only [Row.t,Bool.false_eq_true,ite_true,ite_false] <;>
    apply Nat.sub_le_sub_left <;> gcongr

def stop (r : Row) (m : Bool) (i s : ℕ) :=
  (↑(min (r.a*size m) (r.t m i s)) : ℝ)/((r.a:ℝ)*N)

def top (r : Row) (m : Bool) (i s : ℕ) := r.t m i s-r.a*size m

lemma scaled (hr : r.sound) (m i s) :
    (r.t m i s:ℝ)/(r.a*N:ℝ) = max 0 ((r.point m (Bin.point i 0)-num s)/r.scale) := by
  have ha := hr.2.2.2.2
  have hn := Npos
  have hd := Dpos
  cases m <;> simp only [t,Bool.false_eq_true,ite_true,ite_false,cast_diff,
    ← max_div_div_right (by positivity : 0 ≤ (r.a:ℝ)*N),zero_div,Row.point,step,
    Step.start,speed,Bin.point,scale,num] <;> push_cast <;> congr 1 <;> field_simp <;> ring

lemma top_eq (hr : r.sound) (m i s) :
    r.stop m i s = min (len m) (max 0 ((r.point m (Bin.point i 0)-num s)/r.scale)) ∧
    (r.top m i s:ℝ)/(r.a*N:ℝ) =
      max 0 (max 0 ((r.point m (Bin.point i 0)-num s)/r.scale)-len m) := by
  have ha := hr.2.2.2.2
  have hn := Npos
  have e : ((r.a:ℝ)*size m)/(r.a*N:ℝ) = len m := by rw [size_real]; field_simp
  have hi : 0 ≤ (r.a:ℝ)*N := by positivity
  simp only [stop,top,cast_diff,Nat.cast_min,Nat.cast_mul,← min_div_div_right hi,
    ← max_div_div_right hi,zero_div,sub_div,e,scaled hr,and_self]
lemma stop_gap (hr : r.sound) (m i) {s t : ℕ} (hs : s ≤ t) :
    r.scale*(r.stop m i s-r.stop m i t) ≤ num t-num s := by
  have ha := (params hr).2.2.2.2
  have hv : num s ≤ num t := by unfold num; gcongr
  rw [(top_eq hr _ _ _).1,(top_eq hr _ _ _).1,← le_div_iff₀' ha]
  have h : (r.point m (Bin.point i 0)-num s)/r.scale =
      (r.point m (Bin.point i 0)-num t)/r.scale + (num t-num s)/r.scale := by ring
  have h' := div_nonneg (sub_nonneg.mpr hv) ha.le
  rw [h]
  simp only [min_def,max_def]
  split_ifs <;> linarith

lemma window_eq (hr : r.sound) {F : ℝ → ℝ} (hf : Bounded F) (m i s t) :
    (∫ v in num s..num t, r.call m (clip m F) (Bin.point i 0) v) =
      r.scale*((∫ x in r.stop m i t..r.stop m i s, F x) +
        ((r.top m i s:ℝ) - r.top m i t)/(r.a*N:ℝ)) := by
  rw [window hr (hf.clip_bound m).1, A, A, clipped_area hf,clipped_area hf,
    ← (top_eq hr _ _ _).1,← (top_eq hr _ _ _).1,← (top_eq hr _ _ _).2,← (top_eq hr _ _ _).2]
  unfold area
  rw [← integral_interval_sub_left (a := 0) (c := r.stop m i t) hf.1.intervalIntegrable hf.1.intervalIntegrable]
  ring

def prefixVal (r : Row) (w : ℕ → ℝ) (Y : ℕ → ℕ → ℕ) (m : Bool) (i s : ℕ) :=
  form w (fun j => prim (Y j) r.a (size m) (r.t m i s))

lemma prefix_bound (hr : r.sound) {F : ℝ → ℝ} (hf : Bounded F)
    {k : ℝ} (hk : Regular k F) {v e : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e)
    {w : ℕ → ℝ} {Y : ℕ → ℕ → ℕ}
    (h : ∀ j ≤ size m, nodes w Y j ≤ v*(F (Bin.point j 0)+e))
    (i : ℕ) {s t : ℕ} (hs : s ≤ t) :
    r.prefixVal w Y m i s - r.prefixVal w Y m i t +
      2*r.a*v*((r.top m i s:ℝ)-r.top m i t) ≤
    2*r.a*D*N*v*((∫ x in num s..num t, r.call m (clip m F) (Bin.point i 0) x) +
      e*(num t-num s) + r.scale*error k) := by
  have ha := hr.2.2.2.2
  have hn := Npos
  have hd := Dpos
  have hm : Monotone (fun x => v*(F x + e)) :=
    fun _ _ h' => mul_le_mul_of_nonneg_left (add_le_add (hf.1 h') le_rfl) hv
  have hg := partial_estimate w Y ha (r.t_anti m i hs) (hk.rescale hv e) hm h
  change r.prefixVal w Y m i s - r.prefixVal w Y m i t ≤ 2*r.a^2*N*
    ((∫ x in r.stop m i t..r.stop m i s, v*(F x+e))+error (v*k)) at hg
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hf.1.intervalIntegrable
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,show error (v*k) =
      v * error k by unfold error; ring] at hg
  rw [window_eq hr hf]
  apply (add_le_add hg le_rfl).trans
  have hi := mul_le_mul_of_nonneg_left (stop_gap hr m i hs)
    (show 0 ≤ 2*(r.a:ℝ)*D*N*v*e by positivity)
  unfold scale at hi ⊢
  unfold num at hi ⊢
  field_simp at hi ⊢
  linarith only [mul_le_mul_of_nonneg_left hi hn.le]

end Row
end
end Shannon.Probe.Bin
