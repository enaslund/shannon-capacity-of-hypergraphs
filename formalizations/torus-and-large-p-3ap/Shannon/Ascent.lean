module

public import Shannon.Seed

@[expose] public section

/-!
# Increasing the payment for the auxiliary family

The ratio between two payments can be chosen after the row
comparison has been proved. A finite number of applications gives
a price greater than one.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

variable [regime : Policy] {V : Prices}

def Reach (V : Prices) (f : ℝ → ℝ) :=
  ∃ H : Family, Safe H ∧ Monotone H ∧ ∀ x, -0.5 < x → f x ≤ cash V H x

variable {f g : ℝ → ℝ} {s t ε : ℝ}

lemma Reach.weaken (h : Reach V f) (hg : ∀ x, -0.5 < x → g x ≤ f x) : Reach V g := by
  obtain ⟨H,a,b,c⟩ := h
  exact ⟨H,a,b,fun x hx => (hg x hx).trans (c x hx)⟩

lemma Reach.bound (h : Reach V f) {x} (hx : -0.5 < x) : f x ≤ 1 := by
  obtain ⟨H,_,_,c⟩ := h
  exact (c x hx).trans (cash_bound V _ x).2

theorem Reach.increase {f : Spline} (ht : t ∈ Ioc (0:ℝ) 1) (he : 0 < ε)
    (hf : f.Increasing) (hm : f.v f.n = 1)
    (initial : Reach V (fun x => t*f.val x))
    (step : ∀ s ∈ Icc (1:ℝ) (1/t), Reach V (fun x => s*t*f.val x) →
      Reach V (fun x => s*t*f.val x+ε)) : False := by
  have hp := ht.1
  have hi (n : ℕ) : Reach V (fun x => (1+ε)^n*t*f.val x) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have h := ih.bound (x := 0.5) (by norm_num)
      rw [f.right le_rfl,hm,mul_one] at h
      have hh := step _ ⟨one_le_pow₀ (by linarith),(le_div_iff₀ hp).mpr h⟩ ih
      apply hh.weaken
      intro x hx
      have hj := (hf.bounds x).2.trans_eq hm
      have hk : (1+ε)^n*t*f.val x ≤ 1 :=
        (mul_le_mul_of_nonneg_left hj (by positivity)).trans (by simpa)
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hk he.le]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/t) (by linarith : 1 < 1+ε)
  have h := (hi n).bound (x := 0.5) (by norm_num)
  rw [f.right le_rfl,hm,mul_one] at h
  exact hn.not_ge ((le_div_iff₀ hp).mpr h)

namespace Bid
variable {p : Law} {B : Bid p} {M : ℝ} {F H : Family}

def Long (B : Bid p) (V : Prices) (H F : Family) :=
  ∀ a ∈ Ioc (0:ℝ) 1, B.Context V H F → B.Backed V F a →
  ∀ x, -0.5 < x → 1 < p.L x → a*(B.request x+B.ε) ≤ quote V (F x)

theorem advance (m : p.Clear) (s : Start p) (hb : B.Bounded M)
    (hg : 0 < B.aux (-0.4)) (short : B.Short)
    (d : B.Context V H F) (long : B.Long V H F) :
    ∀ x, -0.5 < x → B.request x+B.ε ≤ cash V F x := by
  obtain ⟨a,ha,h⟩ := seed m s d hb hg
  exact amplify d.mono hb ha h (fun t ht h =>
    short.combine m d h ht.1.le (long t ht d h))

end Bid
end
end Shannon.Row
