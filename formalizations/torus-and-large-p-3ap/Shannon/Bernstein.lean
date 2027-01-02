module

public import Shannon.Quintic

@[expose] public section

/-!
# Checking positivity on a square

These are the Bernstein coefficients in degree five, scaled by
1200, as linear combinations of six equally spaced samples.
-/

namespace Shannon.Bernstein
open Set

def weight (f : Exact → Exact) : ℕ → Exact
  | 0 => 1200*f 0
  | 1 => -1540*f 0+6000*f (1/5)-6000*f (2/5)+4000*f (3/5)-1500*f (4/5)+240*f 1
  | 2 => 1345*f 0-7250*f (1/5)+14750*f (2/5)-11500*f (3/5)+4625*f (4/5)-770*f 1
  | 3 => -770*f 0+4625*f (1/5)-11500*f (2/5)+14750*f (3/5)-7250*f (4/5)+1345*f 1
  | 4 => 240*f 0-1500*f (1/5)+4000*f (2/5)-6000*f (3/5)+6000*f (4/5)-1540*f 1
  | _ => 1200*f 1

def check (f : Exact → Exact → Exact) : Bool :=
  scan (fun i => scan (fun j => Exact.le 0 (weight (fun y =>
    weight (fun x => f x y) i) j)) 6) 6

noncomputable section

def W (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1200*f 0
  | 1 => -1540*f 0+6000*f (1/5)-6000*f (2/5)+4000*f (3/5)-1500*f (4/5)+240*f 1
  | 2 => 1345*f 0-7250*f (1/5)+14750*f (2/5)-11500*f (3/5)+4625*f (4/5)-770*f 1
  | 3 => -770*f 0+4625*f (1/5)-11500*f (2/5)+14750*f (3/5)-7250*f (4/5)+1345*f 1
  | 4 => 240*f 0-1500*f (1/5)+4000*f (2/5)-6000*f (3/5)+6000*f (4/5)-1540*f 1
  | _ => 1200*f 1

variable {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {x y : ℝ}

lemma interpolate (h : Deg 5 f) (t : ℝ) :
    1200*f t = W f 0*(1-t)^5+5*W f 1*t*(1-t)^4+
      10*W f 2*t^2*(1-t)^3+10*W f 3*t^3*(1-t)^2+
      5*W f 4*t^4*(1-t)+W f 5*t^5 := by
  obtain ⟨a,b,c,d,e,k,hf⟩ := h.expand
  simp only [W,hf]
  ring

lemma nonneg (h : Deg 5 f) (hw : ∀ i < 6, 0 ≤ W f i)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ f x := by
  have h₀ := hw 0 (by decide)
  have h₁ := hw 1 (by decide)
  have h₂ := hw 2 (by decide)
  have h₃ := hw 3 (by decide)
  have h₄ := hw 4 (by decide)
  have h₅ := hw 5 (by decide)
  have hu := hx.1
  have hv := sub_nonneg.mpr hx.2
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 1200 by norm_num)
  rw [interpolate h]
  positivity

lemma polynomial (h : ∀ x, Deg 5 (g x)) (i) (hi : i < 6) :
    Deg 5 (fun y => W (fun x => g x y) i) := by
  interval_cases i <;> simp only [W] <;>
    repeat' first | exact h _ | apply Deg.sub | apply Deg.add | apply Deg.scale

lemma real_weight {v : Exact → Exact} (he : ∀ t, (v t).real = f t.real)
    {i} (hi : i < 6) : (weight v i).real = W f i := by
  interval_cases i <;> simp only [weight,W,Exact.real_mul,Exact.real_add,
    Exact.real_sub,Exact.real_neg,he,Exact.real_div,Exact.real_lit] <;> norm_num

theorem square {v : Exact → Exact → Exact} (h : check v = true)
    (h₁ : ∀ y, Deg 5 (fun x => g x y)) (h₂ : ∀ x, Deg 5 (g x))
    (he : ∀ x y, (v x y).real = g x.real y.real)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ g x y := by
  apply nonneg (h₁ y) _ hx
  intro i hi
  apply nonneg (polynomial h₂ i hi) _ hy
  intro j hj
  have hw := Exact.le_iff _ _ |>.mp (scan_iff.mp (scan_iff.mp h i hi) j hj)
  have hh (t) : (weight (fun x => v x t) i).real = W (fun x => g x t.real) i :=
    real_weight (fun x => he x t) hi
  rwa [real_weight (f := fun y => W (fun x => g x y) i) hh hj,
    show (0:Exact).real = 0 by simp] at hw

end
end Shannon.Bernstein
