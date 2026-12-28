module

public import Shannon.FlowerQuote
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# Two additional operations on log estimates

In a comparison of two contacts, it helps to choose the relative
weights at a sum independently of its two references. For positive
weights `m,n` and references `a,b`, the output reference is at most
`(m+n)^2 / (m^2/a + n^2/b)`. Applying `log t ≤ t-1` twice proves
the corresponding affine lower bound.

A second operation passes from a comparison with a square to one
with its nonnegative square root.
-/

namespace Shannon.Flower.Wide
open Tangent

def mixRef (m n a b : ℕ) := (m+n)^2 * a*b / (m*m*b + n*n*a)

def mixed (m n : ℕ) (a b : Price) : Price :=
  if 0 < m ∧ 0 < n ∧ 0 < a.ref ∧ 0 < b.ref ∧ max a.terms.top b.terms.top < denom then
    ⟨mixRef m n a.ref b.ref,combine m n a.terms b.terms,max a.fee b.fee + allowance⟩
  else ⟨0,zero,0⟩

def rooted (a : Price) : Price :=
  if 0 < a.ref ∧ max a.terms.top zero.top < denom then
    ⟨Nat.sqrt (a.ref * scale),combine 1 1 a.terms zero,a.fee + allowance⟩
  else ⟨0,zero,0⟩

private lemma mix_term {m s a t u w : ℝ} (hm : 0 < m) (hs : 0 < s)
    (ha : 0 < a) (ht : 0 < t) (hu : 0 < u) (hw : 0 < w) :
    m*(Real.log u - Real.log a - Real.log w + Real.log t) ≤
      s*u/w + m*m*t/(s*a) - 2*m := by
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < s*u/(m*w) by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < m*t/(s*a) by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hs.ne' hu.ne',
    Real.log_mul hm.ne' hw.ne'] at h₁
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hm.ne' ht.ne',
    Real.log_mul hs.ne' ha.ne'] at h₂
  have e : m * (s*u/(m*w) - 1 + (m*t/(s*a)-1)) =
      s*u/w + m*m*t/(s*a) - 2*m := by field_simp; ring
  rw [← e]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) hm.le

private lemma mixed_log {m n a b : ℕ} {u v : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (ht : 0 < mixRef m n a b) :
    (m:ℝ)*(Real.log u - Real.log (a/(scale:ℝ))) +
      n*(Real.log v - Real.log (b/(scale:ℝ))) ≤
    ((m:ℝ)+n)*(Real.log (u+v) - Real.log (mixRef m n a b/(scale:ℝ))) := by
  have hs : (0:ℝ) < scale := Price.scale_pos
  have h : (mixRef m n a b:ℝ) * (m*m*b + n*n*a) ≤ ((m:ℝ)+n)^2*a*b := by
    exact_mod_cast Nat.div_mul_le_self ((m+n)^2*a*b) (m*m*b+n*n*a)
  have h₁ := mix_term (show (0:ℝ) < m by positivity) (show (0:ℝ) < m+n by positivity)
    (show (0:ℝ) < a/scale by positivity) (show (0:ℝ) < mixRef m n a b/scale by positivity)
    hu (add_pos hu hv)
  have h₂ := mix_term (show (0:ℝ) < n by positivity) (show (0:ℝ) < m+n by positivity)
    (show (0:ℝ) < b/scale by positivity) (show (0:ℝ) < mixRef m n a b/scale by positivity)
    hv (add_pos hu hv)
  have e : ((m:ℝ)+n)*u/(u+v) + ((m:ℝ)+n)*v/(u+v) = m+n := by field_simp
  have d : (m:ℝ)*m*(mixRef m n a b/(scale:ℝ))/((m+n)*(a/(scale:ℝ))) +
      (n:ℝ)*n*(mixRef m n a b/(scale:ℝ))/((m+n)*(b/(scale:ℝ))) ≤ m+n := by
    field_simp
    linarith only [h]
  linarith only [h₁,h₂,e,d]

variable {x : ℕ → ℝ} {a b : Price} {u v : ℝ}

lemma valid_mixed (hx : Bounded x) (m n : ℕ)
    (ha : Price.Valid x a u) (hb : Price.Valid x b v) :
    Price.Valid x (mixed m n a b) (u+v) := by
  refine ⟨add_pos ha.1 hb.1,?_⟩
  unfold mixed
  split
  next h =>
    obtain ⟨hm,hn,ha',hb',hd⟩ := h
    obtain ⟨g,hg,eg⟩ := ha.2 ha'
    obtain ⟨k,hk,ek⟩ := hb.2 hb'
    obtain ⟨z,hz,d⟩ := hg.combine hx hk hd (Nat.add_pos_left hm n)
    intro h
    refine ⟨z,hz,?_⟩
    have h₁ := mul_le_mul_of_nonneg_left
      ((sub_le_sub_left (Nat.cast_le.mpr (le_max_left a.fee b.fee)) _).trans eg)
      (show (0:ℝ) ≤ m by positivity)
    have h₂ := mul_le_mul_of_nonneg_left
      ((sub_le_sub_left (Nat.cast_le.mpr (le_max_right a.fee b.fee)) _).trans ek)
      (show (0:ℝ) ≤ n by positivity)
    have t := mixed_log hm hn ha' hb' ha.1 hb.1 h
    rw [Nat.cast_add]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)+n)
    linarith only [d,h₁,h₂,mul_le_mul_of_nonneg_left t Price.scale_pos.le]
  · simp

lemma valid_rooted (hx : Bounded x) (ha : Price.Valid x a u)
    (hv : 0 ≤ v) (h : u ≤ v^2) : Price.Valid x (rooted a) v := by
  have hp : 0 < v := lt_of_le_of_ne hv (by
    rintro rfl
    simpa using ha.1.trans_le h)
  refine ⟨hp,?_⟩
  unfold rooted
  split
  next hh =>
    obtain ⟨g,hg,eg⟩ := ha.2 hh.1
    obtain ⟨z,hz,d⟩ := hg.combine hx meaning_zero hh.2 (show 0 < 1+1 by decide)
    intro ht
    refine ⟨z,hz,?_⟩
    let r := Nat.sqrt (a.ref*scale)
    have hs := Price.scale_pos
    have hr : (0:ℝ) < r/scale := div_pos (by exact_mod_cast ht) hs
    have hr' : ((r:ℝ)/scale)^2 ≤ a.ref/(scale:ℝ) := by
      have q : (r:ℝ)^2 ≤ a.ref*(scale:ℝ) := by
        exact_mod_cast Nat.sqrt_le' (a.ref*scale)
      field_simp
      simpa [mul_comm] using q
    have h₁ := Real.log_le_log (by positivity) hr'
    have h₂ := Real.log_le_log ha.1 h
    rw [Real.log_pow] at h₁ h₂
    rw [Nat.cast_add]
    change z - _ ≤ scale * (_ - Real.log ((r:ℝ)/scale))
    norm_num at h₁ h₂ d
    linarith only [d,eg,mul_le_mul_of_nonneg_left h₁ hs.le,
      mul_le_mul_of_nonneg_left h₂ hs.le,Nat.cast_nonneg (α := ℝ) a.fee]
  · simp

namespace Quote

def blend (m n : ℕ) : Quote → Quote → Quote
  | .amount p, .amount q => .amount (mixed m n p q)
  | _,_ => .idle

def root : Quote → Quote
  | .amount p => .amount (rooted p)
  | .idle => .idle

variable {p q : Quote}

lemma Valid.blend (hx : Bounded x) (m n : ℕ) (ha : Valid x p u) (hb : Valid x q v) :
    Valid x (blend m n p q) (u+v) := by
  cases p <;> cases q
  · exact add_nonneg ha.nonneg hb.nonneg
  · exact add_nonneg ha.nonneg hb.nonneg
  · exact add_nonneg ha.nonneg hb.nonneg
  · exact valid_mixed hx m n ha hb

lemma Valid.root (hx : Bounded x) (ha : Valid x p u) (hv : 0 ≤ v) (h : u ≤ v^2) :
    Valid x p.root v := by
  cases p
  · exact hv
  · exact valid_rooted hx ha hv h

end Quote
end Shannon.Flower.Wide
