module

public import Shannon.Branched.Tangent

@[expose] public section

/-! # Propagating interpolation errors and integrating the final fields -/

namespace Shannon.Probe.Bin
noncomputable section
open Set MeasureTheory intervalIntegral

def loss (m : Bool) : List Row → ℝ
  | [] => 0
  | r::rs => r.stretch m*loss m rs + 2*r.scale*error (speed rs)

def totalLoss (m : Bool) (rs : List Row) := (len m:ℝ)*loss m rs + error (speed rs)

def test (m : Bool) (rs : List Row) (j : ℕ) :=
  let A := eval m rs
  acc (A.value j) (size m)

def units (m : Bool) (rs : List Row) := 2*N*(eval m rs).den*D

variable {rs : List Row} (h : ∀ r ∈ rs, r.good)

include h in
lemma denominator (m : Bool) : 0 < units m rs := by
  have he : 0 < (eval m rs).den := by
    induction rs with
    | nil => exact Nat.zero_lt_one
    | cons r rs ih =>
      have hh := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
      have hr := h r (by simp)
      have ha := hr.1.1.2.2.2.2
      have hu := hr.2.2.2.2.2.2
      simp only [eval,Row.next,N]
      positivity
  unfold units N D
  positivity

lemma loss_nonneg (m : Bool) (rs : List Row) : 0 ≤ loss m rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have hk : 0 ≤ speed rs := by
      cases rs <;> simp only [speed,Row.speed,num] <;> positivity
    simp only [loss,Row.stretch,Row.scale,num,error]
    split <;> positivity

variable [regime : Policy] (V : Prices)

include h in
lemma inductive_estimate (m : Bool) (y : ℝ) (hy : 0 < y) (j : ℕ) (hj : j ≤ size m) :
    nodes (weight V y) (eval m rs).value j ≤ factor V (eval m rs).den y*
      (model V m rs (point j 0)+loss m rs) := by
  induction rs generalizing j y with
  | nil => simp [nodes,form,eval,model,loss]
  | cons r rs ih =>
    have hs (x) (hx : x ∈ rs) := h x (List.mem_cons_of_mem r hx)
    have ht (x) (hx : x ∈ rs) := (hs x hx).1.1
    exact Row.advance (h r (by simp)) hy j (model_bounded V ht m)
      (model_regular V ht m) (loss_nonneg m rs) (fun _ ha _ hb => ih hs _ ha _ hb)

def gross (m : Bool) (rs : List Row) :=
  ∫ x in (0:ℝ)..len m, model V m rs x

include h in
lemma final_bound (m : Bool) :
    form (weight V 1) (test m rs) / units m rs ≤
      (2.125/(2+saved V))*(gross V m rs + totalLoss m rs) := by
  have hc := saved_nonneg V
  have hl := loss_nonneg m rs
  have hs (x) (hx : x ∈ rs) := (h x hx).1.1
  let v := factor V (eval m rs).den 1
  let e := loss m rs
  have hv : 0 ≤ v := by unfold v factor; positivity
  have hg := (model_bounded V hs m).1
  have hm : Monotone (fun x => v*(model V m rs x+e)) :=
    fun _ _ h' => mul_le_mul_of_nonneg_left (add_le_add (hg h') le_rfl) hv
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hb := ((model_regular V hs m).rescale hv e).between hm
    (inductive_estimate h V m 1 zero_lt_one) ht ht (Nat.zero_le (size m))
    (fun _ => le_rfl) le_rfl (fun _ => rfl)
  have hn := Npos
  have hpt : point (size m) 0 = len m := by
    rw [point,add_zero,size_real,mul_div_cancel_right₀ _ hn.ne']
  have h₀ : point 0 0 = 0 := by simp [point]
  rw [hpt,h₀,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hg.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    show error (v*speed rs)=v*error (speed rs) by unfold error; ring] at hb
  simp only [primitive,sumTo,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,
    sub_zero,← form_acc] at hb
  rw [div_le_iff₀ (show 0 < (units m rs:ℝ) by exact_mod_cast denominator h m)]
  apply ((div_le_iff₀ (by positivity : 0 < (2:ℝ)*N)).mp hb).trans_eq
  unfold v e factor gross totalLoss units
  push_cast
  ring

end
end Shannon.Probe.Bin

