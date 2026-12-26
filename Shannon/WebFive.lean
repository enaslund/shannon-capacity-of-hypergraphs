module

public import Shannon.WebGains

@[expose] public section

/-!
# Five prescribed ranks with the enlarged Fano square

Each unrestricted selector is used twice before taking the marginal
that feeds the next prescribed rank. The last selector uses the signed
price at the fourth ordinary arm.
-/

namespace Shannon.Web.Model
open Tensor Target Layer.Active
open CapFull (P P1 P2 P3 eps)
open CapFull.Early (half point_top)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Shannon.Layer.maps

variable {V : Global cap} {k : ℝ}
  {E : Type} [AddCommGroup E] [Module Flags.F E] [Finite E]

private lemma scale_signed {a b r z : ℝ} (hr : 0 ≤ r)
    (ha : a = r*12) (hb : b = r*z) :
    A V a b b = r*A V 12 z z := by
  rw [A,A,← signed.scale V _ hr]
  congr 1
  funext i
  fin_cases i <;> simp [ha,hb]

private lemma step {d : ℕ} {f u p v r z : ℝ}
    (hs : Select V E d p v) (hu : Bound E V d u)
    (hr : 0 ≤ r) (ha : p*(1/2^(d+1))^2/2 = r*12)
    (hb : (1-1/2^(d+1))*(u+1/2^(d+1)*v/2) = r*z)
    (hf : f = r*A V 12 z z + (1-p)*(1/2^(d+1))^2/2) :
    Bound E V (d+1) f := by
  rw [hf,← scale_signed hr ha hb]
  exact hs.step hu

variable (g : Gains V k) (ctx : Ctx V E)


section
include g

private lemma one_box : f1 V k ∈ Set.Icc (0:ℝ) 1 := by
  have h := M_box (V := V) g.box
  norm_num [Interval.Holds] at h
  norm_num [f1,Set.mem_Icc]
  constructor <;> linarith

private lemma two_box : f2 V k ∈ Set.Icc (0:ℝ) 1 := by
  have h := t_box (V := V) g.box
  norm_num [Interval.Holds] at h
  norm_num [f2,P1,eps,Set.mem_Icc]
  constructor <;> linarith

private lemma three_box : f3 V k ∈ Set.Icc (0:ℝ) 1 := by
  have h := s_box (V := V) g.box
  norm_num [Interval.Holds] at h
  norm_num [f3,P2,Set.mem_Icc]
  constructor <;> linarith

private lemma four_box : f4 V k ∈ Set.Icc (0:ℝ) 1 := by
  have h := c_box (V := V) g.box
  norm_num [Interval.Holds] at h
  norm_num [f4,P3,Set.mem_Icc]
  constructor <;> linarith

private lemma R1_box {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    R1 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := i_box (V := V) g.box
  norm_num [Interval.Holds] at h
  have hu := half (V := V) (half (V := V) (half (V := V) (keep g hz)))
  unfold R1 eps
  constructor <;> linarith [hu.1,hu.2]

private lemma R2_box {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    R2 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := a_box (V := V) g.box
  norm_num [Interval.Holds] at h
  have hu := keep g hz
  unfold R2
  constructor <;> linarith [hu.1,hu.2]

private lemma R3_box {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    R3 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := b_box (V := V) g.box
  norm_num [Interval.Holds] at h
  have hu := keep g hz
  unfold R3
  constructor <;> linarith [hu.1,hu.2]

private lemma R4_box {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    R4 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := o_box (V := V) g.box
  norm_num [Interval.Holds] at h
  have hu := keep g hz
  unfold R4
  constructor <;> linarith [hu.1,hu.2]

end

include g ctx in
private lemma one : Bound E V 1 (f1 V k) := by
  have h := point_zero V (show 3 ≤ 7 by decide)
  norm_num at h
  have h₇ : P V (P V (P V (P V (L0 V)))) ≤ Points.price V 7 0/128 := h
  refine step (r := (1-1/128)/96) (z := H V k) (ctx.seven.weaken h₇)
    (initial E V) (by norm_num) (by norm_num) ?_ ?_
  · rw [H_eq g.box]; ring
  · unfold f1 M pair; ring

include g in
private lemma rare_arm :
    ((1-eps)/96)*I V k ≤ Points.price V 3 0/64 +
      K V (3/32+Points.price V 5 0/2048) (5/32) (1/256) := by
  have h₃ := point_zero V (show 3 ≤ 3 by decide)
  have h₅ := point_zero V (show 3 ≤ 5 by decide)
  have h₅' := point_top V 5 (z := 0) ⟨le_refl 0,zero_le_one⟩
  have hp := Points.at_least_one V (by decide : 0 < 5) 0
  norm_num at h₃ h₅ h₅'
  have t₃ : L0 V ≤ Points.price V 3 0/8 := h₃
  have t₅ : P V (P V (L0 V)) ≤ Points.price V 5 0/32 := h₅
  have hK := g.small (3/32+Points.price V 5 0/2048) (5/32)
    (by linarith only [hp]) (by linarith only [h₅'])
  rw [show (5:ℝ)/32/40 = 1/256 by norm_num] at hK
  rw [I_eq g.box]
  norm_num [eps,div_eq_mul_inv] at hK ⊢
  linarith only [hK,t₃,t₅]

include g ctx in
private lemma rare_return {z : ℝ} (hz : Uniform E V 1 z) (h : z ∈ Set.Icc (0:ℝ) 1) :
    Select V E 1 P1 (R1 V k z) := by
  refine (ctx.rare hz).weaken ?_
  have h₆ := point_price g (show 3 ≤ 6 by decide) h.1 h.2
  norm_num at h₆
  have t₆ : P V (P V (P V (L V k z))) ≤ Points.price V 6 z/64 := h₆
  have hr : 0 ≤ (1-eps)/96 := by norm_num [eps]
  have hs := scale_signed (V := V) (a := 7/64) (z := I V k) hr
    (by norm_num [eps]) rfl
  have hp := mul_nonneg hr (I_box (V := V) g.box).nonneg
  have hm := A_mono V _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 7/64) hp hp (rare_arm g) (rare_arm g)
  rw [hs] at hm
  unfold R1 i pair
  apply add_le_add hm
  unfold eps
  linarith only [t₆]

include g ctx in
private lemma two : Bound E V 2 (f2 V k) := by
  have h := one g ctx
  have h₁ := rare_return g ctx (Valued.all h) (one_box g)
  have h₂ : Select V E 1 P1 (v1 V k) :=
    rare_return g ctx h₁.all (R1_box g (one_box g))
  refine step (r := P1/384) (z := T V k) h₂ h
    (by norm_num [P1,eps]) (by ring) ?_ ?_
  · rw [T_eq g.box]; unfold P1 eps f1; ring
  · unfold f2 t pair; ring

include g ctx in
private lemma second_return (h₁ : Bound E V 1 (f1 V k)) {z : ℝ}
    (hz : Uniform E V 2 z) (h : z ∈ Set.Icc (0:ℝ) 1) :
    Select V E 2 P2 (R2 V k z) := by
  rw [show P2 = 1 - (1/2^(1+1))/2 + 3*(1/2^(1+1))^2/4 - (1/2^(1+1))^3/4 by norm_num [P2]]
  refine (ctx.returns h₁ hz).weaken ?_
  have h₃ := point_price g (show 3 ≤ 3 by decide) h.1 h.2
  norm_num at h₃
  have t₃ : L V k z ≤ Points.price V 3 z/8 := h₃
  unfold R2 a pair
  apply add_le_add
  · rw [div_eq_inv_mul,← scale_signed (z := 9*M V k/2) (by norm_num : (0:ℝ) ≤ (512:ℝ)⁻¹)
      (a := (1-1/2^(1+1))*(1/2^(1+1))^2/2)
      (b := (1-1/2^(1+1))*(1+(1/2^(1+1))/2)*f1 V k)
      (by norm_num) (by unfold f1; ring)]
  · linarith only [t₃]

include g ctx in
private lemma three : Bound E V 3 (f3 V k) := by
  have h := two g ctx
  have h₁ := one g ctx
  have hz : f2 V k ∈ Set.Icc (0:ℝ) 1 :=
    two_box g
  have h₂ := second_return g ctx h₁ (Valued.all h) hz
  have h₃ : Select V E 2 P2 (v2 V k) :=
    second_return g ctx h₁ h₂.all (R2_box g hz)
  refine step (r := P2/1536) (z := W V k) h₃ h
    (by norm_num [P2]) (by ring) ?_ ?_
  · rw [W_eq g.box]; unfold P2; ring
  · unfold f3 s pair; ring

include g ctx in
private lemma third_return (h₂ : Bound E V 2 (f2 V k)) {z : ℝ}
    (hz : Uniform E V 3 z) (h : z ∈ Set.Icc (0:ℝ) 1) :
    Select V E 3 P3 (R3 V k z) := by
  rw [show P3 = 1 - (1/2^(2+1))/2 + 3*(1/2^(2+1))^2/4 - (1/2^(2+1))^3/4 by norm_num [P3]]
  refine (ctx.returns h₂ hz).weaken ?_
  have h₃ := point_price g (show 3 ≤ 3 by decide) h.1 h.2
  norm_num at h₃
  have t₃ : L V k z ≤ Points.price V 3 z/8 := h₃
  unfold R3 b pair
  apply add_le_add
  · rw [mul_div_right_comm,← scale_signed (z := B V k) (by norm_num : (0:ℝ) ≤ 7/12288)
      (a := (1-1/2^(2+1))*(1/2^(2+1))^2/2)
      (b := (1-1/2^(2+1))*(1+(1/2^(2+1))/2)*f2 V k)
      (by norm_num) (by rw [B_eq g.box]; ring)]
  · linarith only [t₃]

include g ctx in
theorem four : Bound E V 4 (f4 V k) := by
  have h := three g ctx
  have h₂ := two g ctx
  have hz : f3 V k ∈ Set.Icc (0:ℝ) 1 :=
    three_box g
  have h₃ := third_return g ctx h₂ (Valued.all h) hz
  have h₄ : Select V E 3 P3 (v3 V k) :=
    third_return g ctx h₂ h₃.all (R3_box g hz)
  refine step (r := P3/6144) (z := C V k) h₄ h
    (by norm_num [P3]) (by ring) ?_ ?_
  · rw [C_eq g.box]; unfold P3; ring
  · unfold f4 c pair; ring


include g ctx in
private lemma fourth_return (h₃ : Bound E V 3 (f3 V k)) {z : ℝ}
    (hz : Uniform E V 4 z) (h : z ∈ Set.Icc (0:ℝ) 1) :
    Select V E 4 P4 (R4 V k z) := by
  rw [show P4 = 1 - (1/2^(3+1))/2 + 3*(1/2^(3+1))^2/4 - (1/2^(3+1))^3/4 by norm_num [P4]]
  refine (ctx.returns h₃ hz).weaken ?_
  have h₄ := point_price g (show 3 ≤ 3 by decide) h.1 h.2
  norm_num at h₄
  have t₃ : L V k z ≤ Points.price V 3 z/8 := h₄
  unfold R4 o pair
  apply add_le_add
  · rw [mul_div_right_comm,← scale_signed (z := O V k) (by norm_num : (0:ℝ) ≤ 15/98304)
      (a := (1-1/2^(3+1))*(1/2^(3+1))^2/2)
      (b := (1-1/2^(3+1))*(1+(1/2^(3+1))/2)*f3 V k)
      (by norm_num) (by rw [O_eq g.box]; ring)]
  · linarith only [t₃]

include g ctx in
theorem five : Bound E V 5 (fraction V k) := by
  have h := four g ctx
  have h₃ := three g ctx
  have h₄ := fourth_return g ctx h₃ (Valued.all h) (four_box g)
  have h₅ : Select V E 4 P4 (v4 V k) :=
    fourth_return g ctx h₃ h₄.all (R4_box g (four_box g))
  refine step (r := P4/24576) (z := D V k) h₅ h
    (by norm_num [P4]) (by ring) ?_ ?_
  · rw [D_eq g.box]; unfold P4; ring
  · rw [fraction,selected]
    norm_num [p₄,P4,d,pair]
    ring

end Shannon.Web.Model
