module

public import Shannon.CapFourBounds
public import Shannon.ActiveSelect

@[expose] public section

/-!
# Four steps of the prescribed-rank estimate

The initial selector uses seven rows. Each of the next three selectors
can also be applied to the unrestricted system at its own dimension.
We make two such applications before using its marginal in the step
to the next dimension. All signed estimates use the same normalization,
with centre weight twelve.
-/

namespace Shannon.CapFull

open Tensor Target Layer.Active Early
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

include g ctx in
private lemma one : Bound E V 1 (f1 V k) := by
  have h := point_zero g (show 3 ≤ 7 by decide)
  norm_num at h
  have h₇ : P V (P V (P V (P V (L0 V k)))) ≤ Points.price V 7 0/128 := h
  refine step (r := (1-1/128)/96) (z := H V k) (ctx.seven.weaken h₇)
    (initial E V) (by norm_num) (by norm_num) ?_ ?_
  · unfold H; ring
  · unfold f1 M; ring

include g in
private lemma rare_arm :
    ((1-eps)/96)*I V k ≤ Points.price V 3 0/64 +
      K V (3/32+Points.price V 5 0/2048) (5/32) (1/256) := by
  have h₃ := point_zero g (show 3 ≤ 3 by decide)
  have h₅ := point_zero g (show 3 ≤ 5 by decide)
  have h₅' := point_top V 5 (z := 0) ⟨le_refl 0,zero_le_one⟩
  have hp := Points.at_least_one V (by decide : 0 < 5) 0
  norm_num at h₃ h₅ h₅'
  have t₃ : L0 V k ≤ Points.price V 3 0/8 := h₃
  have t₅ : P V (P V (L0 V k)) ≤ Points.price V 5 0/32 := h₅
  have hK := g.small (3/32+Points.price V 5 0/2048) (5/32)
    (by linarith only [hp]) (by linarith only [h₅'])
  rw [show (5:ℝ)/32/40 = 1/256 by norm_num] at hK
  norm_num [I,eps,div_eq_mul_inv] at hK ⊢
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
  have hp := mul_nonneg hr (I_box g).1.le
  have hm := A_mono V _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 7/64) hp hp (rare_arm g) (rare_arm g)
  rw [hs] at hm
  unfold R1 i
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
  · unfold T P1 eps f1; ring
  · unfold f2 t; ring

include g ctx in
private lemma second_return (h₁ : Bound E V 1 (f1 V k)) {z : ℝ}
    (hz : Uniform E V 2 z) (h : z ∈ Set.Icc (0:ℝ) 1) :
    Select V E 2 P2 (R2 V k z) := by
  rw [show P2 = 1 - (1/2^(1+1))/2 + 3*(1/2^(1+1))^2/4 - (1/2^(1+1))^3/4 by norm_num [P2]]
  refine (ctx.returns h₁ hz).weaken ?_
  have h₃ := point_price g (show 3 ≤ 3 by decide) h.1 h.2
  norm_num at h₃
  have t₃ : L V k z ≤ Points.price V 3 z/8 := h₃
  unfold R2 a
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
    ⟨(two_box g).1.le,(two_box g).2.trans (by norm_num)⟩
  have h₂ := second_return g ctx h₁ (Valued.all h) hz
  have h₃ : Select V E 2 P2 (v2 V k) :=
    second_return g ctx h₁ h₂.all (R2_box g hz)
  refine step (r := P2/1536) (z := W V k) h₃ h
    (by norm_num [P2]) (by ring) ?_ ?_
  · unfold W P2; ring
  · unfold f3 s; ring

include g ctx in
private lemma third_return (h₂ : Bound E V 2 (f2 V k)) {z : ℝ}
    (hz : Uniform E V 3 z) (h : z ∈ Set.Icc (0:ℝ) 1) :
    Select V E 3 P3 (R3 V k z) := by
  rw [show P3 = 1 - (1/2^(2+1))/2 + 3*(1/2^(2+1))^2/4 - (1/2^(2+1))^3/4 by norm_num [P3]]
  refine (ctx.returns h₂ hz).weaken ?_
  have h₃ := point_price g (show 3 ≤ 3 by decide) h.1 h.2
  norm_num at h₃
  have t₃ : L V k z ≤ Points.price V 3 z/8 := h₃
  unfold R3 b
  apply add_le_add
  · rw [mul_div_right_comm,← scale_signed (z := B V k) (by norm_num : (0:ℝ) ≤ 7/12288)
      (a := (1-1/2^(2+1))*(1/2^(2+1))^2/2)
      (b := (1-1/2^(2+1))*(1+(1/2^(2+1))/2)*f2 V k)
      (by norm_num) (by unfold B; ring)]
  · linarith only [t₃]

include g ctx in
theorem four : Bound E V 4 (f4 V k) := by
  have h := three g ctx
  have h₂ := two g ctx
  have hz : f3 V k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(three_box g).1.le,(three_box g).2.trans (by norm_num)⟩
  have h₃ := third_return g ctx h₂ (Valued.all h) hz
  have h₄ : Select V E 3 P3 (v3 V k) :=
    third_return g ctx h₂ h₃.all (R3_box g hz)
  refine step (r := P3/6144) (z := C V k) h₄ h
    (by norm_num [P3]) (by ring) ?_ ?_
  · unfold C P3; ring
  · unfold f4 c; ring

end Shannon.CapFull
