module

public import Shannon.Refund
public import Shannon.Lookup

@[expose] public section

/-!
# Degree-five interpolation and integration

For a polynomial on a segment we only use the elementary Horner
description. This also handles segments of length zero.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory intervalIntegral

def Deg : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∃ a, ∀ t, f t = a
  | n+1, f => ∃ a g, Deg n g ∧ ∀ t, f t = a+t*g t

namespace Deg
variable {m n : ℕ} {f g : ℝ → ℝ} {x y k : ℝ}

theorem const (k) : Deg n (fun _ => k) := by
  induction n generalizing k with
  | zero => exact ⟨k,fun _ => rfl⟩
  | succ n ih => exact ⟨k,_,ih 0,by simp⟩

theorem affine (x y) : Deg 1 (fun t => x+y*t) :=
  ⟨x,_,const y,by simp [mul_comm]⟩

theorem segment (x y) : Deg 1 (fun t => blend t x y) :=
  ⟨x,_,const (y-x),by intro t; unfold blend; ring⟩

theorem add (hf : Deg n f) (hg : Deg n g) : Deg n (fun t => f t + g t) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a+b,by simp [ha,hb]⟩
  | succ n ih =>
    obtain ⟨a,A,h,e⟩ := hf
    obtain ⟨b,B,k,d⟩ := hg
    exact ⟨a+b,_,ih h k,by intro t; dsimp only; rw [e,d]; ring⟩

theorem scale (hf : Deg n f) (k) : Deg n (fun t => k*f t) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,ha⟩ := hf
    exact ⟨k*a,by simp [ha]⟩
  | succ n ih =>
    obtain ⟨a,A,h,e⟩ := hf
    exact ⟨k*a,_,ih h,by intro t; dsimp only; rw [e]; ring⟩

theorem times (hf : Deg n f) (k) : Deg n (fun t => f t*k) := by
  simpa [mul_comm] using hf.scale k

theorem div (hf : Deg n f) (k) : Deg n (fun t => f t/k) := by
  simp_rw [div_eq_mul_inv]
  exact hf.times _

theorem sub (hf : Deg n f) (hg : Deg n g) : Deg n (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem next (hf : Deg n f) : Deg (n+1) f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,ha⟩ := hf
    exact ⟨a,_,const 0,by simp [ha]⟩
  | succ n ih =>
    obtain ⟨a,A,h,e⟩ := hf
    exact ⟨a,A,ih h,e⟩

theorem mono (h : m ≤ n) (hf : Deg m f) : Deg n f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.next

theorem mul (hf : Deg m f) (hg : Deg n g) : Deg (n+m) (fun t => f t*g t) := by
  induction m generalizing f with
  | zero =>
    obtain ⟨a,ha⟩ := hf
    simp only [ha,Nat.add_zero]
    exact hg.scale _
  | succ m ih =>
    obtain ⟨a,A,h,e⟩ := hf
    have hu : Deg (n+m+1) (fun t => t*(A t*g t)) := ⟨0,_,ih h,by simp⟩
    have hv := (mono (Nat.le_add_right n (m+1)) (hg.scale a)).add hu
    simpa only [e,add_mul,mul_assoc] using hv

theorem cont (hf : Deg n f) : Continuous f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,ha⟩ := hf
    rw [show f = fun _ => a from funext ha]; exact continuous_const
  | succ n ih =>
    obtain ⟨a,A,h,e⟩ := hf
    rw [show f = fun t => a+t*A t from funext e]
    exact continuous_const.add (continuous_id.mul (ih h))

theorem expand (hf : Deg 5 f) :
    ∃ a b c d e k, ∀ t, f t = a+t*(b+t*(c+t*(d+t*(e+t*k)))) := by
  simp only [Deg] at hf
  obtain ⟨a,_,⟨b,_,⟨c,_,⟨d,_,⟨e,_,⟨k,h₅⟩,h₄⟩,h₃⟩,h₂⟩,h₁⟩,h₀⟩ := hf
  exact ⟨a,b,c,d,e,k,by simp [h₀,h₁,h₂,h₃,h₄,h₅]⟩

def boole (f : ℝ → ℝ) :=
  (7*f 0+32*f (1/4)+12*f (1/2)+32*f (3/4)+7*f 1)/90

lemma integrate (h : Deg 5 f) : (∫ t in (0:ℝ)..1, f t) = boole f := by
  obtain ⟨a,b,c,d,e,k,hh⟩ := h.expand
  let F (t : ℝ) := a*t+b*t^2/2+c*t^3/3+d*t^4/4+e*t^5/5+k*t^6/6
  have hd (t : ℝ) : HasDerivAt F (f t) t := by
    have hp (u : ℝ) (n : ℕ) := (((hasDerivAt_id' t).fun_pow n).const_mul u).div_const (n:ℝ)
    apply ((((((hasDerivAt_id' t).const_mul a).fun_add (hp b 2)).fun_add
      (hp c 3)).fun_add (hp d 4)).fun_add (hp e 5) |>.fun_add (hp k 6)).congr_deriv
    rw [hh]; norm_num; ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (h.cont.intervalIntegrable _ _),boole]
  simp only [F,hh]; ring

end Deg
end
end Shannon
