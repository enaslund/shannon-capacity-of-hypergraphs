module

public import Corners.Circle.Sharp

/-! # Torus products with a common dilation -/

@[expose] public section
noncomputable section
namespace Corners.Product
open MeasureTheory Set Filter Topology

variable {d e q r : ℕ} {S : Block d} {T : Block e}

def left (d e r : ℕ) (x : Torus (d+e)) : Torus d := fun i => r • x (Fin.castAdd _ i)
def right (d e q : ℕ) (x : Torus (d+e)) : Torus e := fun i => q • x (Fin.natAdd _ i)

def combine (q r : ℕ) (S : Block d) (T : Block e) : Block (d+e) :=
  {z | (left d e r z.1,left d e r z.2) ∈ S ∧ (right d e q z.1,right d e q z.2) ∈ T}

lemma scale (d : ℕ) (hq : 0 < q) : MeasurePreserving (fun x : Torus d => q • x) := by
  rw [volume_pi]
  exact measurePreserving_pi (β := fun _ : Fin d => UnitAddCircle) (fun _ => volume) (fun _ => volume) fun _ => nsmul_preserves hq

lemma combined (hq : 0 < q) (hr : 0 < r) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasurableSet (combine q r S T) ∧
    volume.real (combine q r S T) = volume.real S * volume.real T := by
  let f (x : Torus (d+e)) : Torus d × Torus e := (left d e r x,right d e q x)
  have h : MeasurePreserving f :=
    ((scale d hr).prod (scale e hq)).comp
      ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => UnitAddCircle)).comp
        (volume_preserving_arrowCongr' finSumFinEquiv.symm
          (MeasurableEquiv.refl UnitAddCircle) (MeasurePreserving.id volume)))
  let π (z : Torus (d+e) × Torus (d+e)) :=
    (((f z.1).1,(f z.2).1),((f z.1).2,(f z.2).2))
  have g : MeasurePreserving π :=
    (Riesz.Axis.interlace volume volume volume volume).comp (h.prod h)
  exact ⟨(hS.prod hT).preimage g.measurable,
    (g.measureReal_preimage (hS.prod hT).nullMeasurableSet).trans (measureReal_prod_prod _ _)⟩

def join (q r : ℕ) (a : Torus d → Vec d) (b : Torus e → Vec e) (x : Torus (d+e)) :=
  Fin.append (a (left d e r x)) (b (right d e q x))

lemma join_lift {a : Torus d → Vec d} {b : Torus e → Vec e} (ha : Lift q a) (hb : Lift r b) :
    Lift (q*r) (join q r a b) := by
  have hx : Measurable (left d e r) := by unfold left; fun_prop
  have hy : Measurable (right d e q) := by unfold right; fun_prop
  obtain ⟨M,hM⟩ := ha.2.1
  obtain ⟨N,hN⟩ := hb.2.1
  refine ⟨Measurable.of_eval fun i => ?_,⟨max M N,fun x i => ?_⟩,fun x i => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa [join,Function.comp_def] using (measurable_pi_apply i).comp (ha.1.comp hx)
    | right i => simpa [join,Function.comp_def] using (measurable_pi_apply i).comp (hb.1.comp hy)
  · induction i using Fin.addCases with
    | left i => simpa [join] using (hM (left d e r x) i).trans (le_max_left M N)
    | right i => simpa [join] using (hN (right d e q x) i).trans (le_max_right M N)
  · induction i using Fin.addCases with
    | left i => simp [join,ha.2.2,left,mul_smul]
    | right i => rw [mul_comm q r]; simp [join,hb.2.2,right,mul_smul]

lemma left_add (x y : Torus (d+e)) :
    left d e r (x+y) = left d e r x + left d e r y := by ext; simp [left,smul_add]

lemma right_add (x y : Torus (d+e)) :
    right d e q (x+y) = right d e q x + right d e q y := by ext; simp [right,smul_add]

lemma joins {a b c : Torus d → Vec d} {u v w : Torus e → Vec e}
    (h : ∀ x y, (x,y) ∈ S → a x + b y = c (x+y))
    (k : ∀ x y, (x,y) ∈ T → u x + v y = w (x+y)) (x y) (hx : (x,y) ∈ combine q r S T) :
    join q r a u x + join q r b v y = join q r c w (x+y) := by
  funext i
  induction i using Fin.addCases with
  | left i => simpa [join,left_add] using congrFun (h _ _ hx.1) i
  | right i => simpa [join,right_add] using congrFun (k _ _ hx.2) i

lemma steps (h : Steps q S) (k : Steps r T) : Steps (q*r) (combine q r S T) := by
  intro x y t h₀ h₁ h₂ i
  have u := h (left d e r x) (left d e r y) (left d e r t) h₀.1
    (by rw [← left_add]; exact h₁.1) (by rw [← left_add]; exact h₂.1)
  have v := k (right d e q x) (right d e q y) (right d e q t) h₀.2
    (by rw [← right_add]; exact h₁.2) (by rw [← right_add]; exact h₂.2)
  induction i using Fin.addCases with
  | left i => simpa [left,mul_smul,smul_add] using u i
  | right i => rw [mul_comm q r]; simpa [right,mul_smul,smul_add] using v i

lemma best_mul {P : Block d → Prop} (hp : P ∅) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ S, MeasurableSet S → P S → volume.real S * a ≤ b) : best P * a ≤ b := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa
  rw [← le_div_iff₀ ha]
  exact (best_spec hp).mpr fun S hm hs => (le_div_iff₀ ha).mpr (h S hm hs)

lemma multiply {P : Block d → Prop} {Q : Block e → Prop} {R : Block (d+e) → Prop}
    (hp : P ∅) (hq : Q ∅) (hr : R ∅)
    (h : ∀ S T, P S → Q T → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ R (combine q r S T)) :
    best P * best Q ≤ best R := by
  refine best_mul hp (best_bounds hq).1 (best_bounds hr).1 fun S hm hS => ?_
  rw [mul_comm]
  refine best_mul hq measureReal_nonneg (best_bounds hr).1 fun T hn hT => ?_
  obtain ⟨q,r,hu,hv,h⟩ := h S T hS hT
  obtain ⟨hm,he⟩ := combined hu hv hm hn
  rw [mul_comm,← he]
  exact (best_spec hr).mp le_rfl _ hm h

theorem sums (d e : ℕ) : v d * v e ≤ v (d+e) := by
  apply multiply (empty_common d).sums (empty_common e).sums (empty_common _).sums
  rintro S T ⟨q,a,b,c,hq,ha,hb,hc,h⟩ ⟨r,u,z,t,hr,hu,hz,ht,k⟩
  exact ⟨q,r,hq,hr,q*r,_,_,_,Nat.mul_pos hq hr,join_lift ha hu,join_lift hb hz,
    join_lift hc ht,joins h k⟩

theorem common (d e : ℕ) : v₀ d * v₀ e ≤ v₀ (d+e) := by
  apply multiply (empty_common d) (empty_common e) (empty_common _)
  rintro S T ⟨a,ha,h⟩ ⟨b,hb,k⟩
  exact ⟨1,1,one_pos,one_pos,_,join_lift ha hb,joins h k⟩

theorem corners (d e : ℕ) : w d * w e ≤ w (d+e) := by
  apply multiply (empty_steps d) (empty_steps e) (empty_steps _)
  rintro S T ⟨q,hq,h⟩ ⟨r,hr,k⟩
  exact ⟨q,r,hq,hr,q*r,Nat.mul_pos hq hr,steps h k⟩

lemma cube_value (n : ℕ) : (3/4:ℝ)^n ≤ v₀ n ∧ (3/4:ℝ)^n ≤ w n := by
  induction n with
  | zero =>
    have h : Common (Set.univ : Block 0) :=
      ⟨_,lift_canonical 1 0,fun _ _ _ => funext fun i => Fin.elim0 i⟩
    have k : CornersLift (Set.univ : Block 0) :=
      ⟨1,one_pos,fun _ _ _ _ _ _ i => Fin.elim0 i⟩
    have a := (best_spec (empty_common 0)).mp le_rfl _ MeasurableSet.univ h
    have b := (best_spec (empty_steps 0)).mp le_rfl _ MeasurableSet.univ k
    simpa [v₀,w] using And.intro a b
  | succ n ih =>
    obtain ⟨a,_,b⟩ := Halves.exact_one
    rw [pow_succ]
    exact ⟨(mul_le_mul_of_nonneg_right ih.1 (by norm_num : 0 ≤ (3/4:ℝ))).trans
      (by rw [← a]; exact common n 1),
      (mul_le_mul_of_nonneg_right ih.2 (by norm_num : 0 ≤ (3/4:ℝ))).trans
      (by rw [← b]; exact corners n 1)⟩

theorem corner_limit : Tendsto (fun d : ℕ => w d ^ (d⁻¹ : ℝ)) atTop (𝓝 cLift) :=
  rate_limit (M := 1) (fun d => lt_of_lt_of_le (by positivity) (cube_value d).2)
    corners le_rfl (fun d _ => (w_bounds d).2.trans_eq (one_pow _).symm)

end Corners.Product
