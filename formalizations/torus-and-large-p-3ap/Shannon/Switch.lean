module

public import Shannon.Means

@[expose] public section

/-! # Breaking a segment where two affine functions meet -/

namespace Shannon
open Set

def Exact.switch (a b c d : Exact) :=
  if le a c && le b d || le c a && le d b then 1
  else (a-c)/(a-c-(b-d))

noncomputable section

def aligned (a b c d : ℝ) := (a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b)

def switch (a b c d : ℝ) : ℝ :=
  if (a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b) then 1
  else (a-c)/(a-c-(b-d))

@[simp] lemma Exact.real_switch (a b c d : Exact) :
    (Exact.switch a b c d).real = Shannon.switch a.real b.real c.real d.real := by
  simp only [Exact.switch,Bool.or_eq_true,Bool.and_eq_true,Exact.le_iff,Shannon.switch]
  split <;> simp

variable {a b c d u v : ℝ}

lemma aligned.min_eq (h : aligned a b c d) (hv : v ∈ Icc (0:ℝ) 1) :
    min (blend v a b) (blend v c d) = blend v (min a c) (min b d) := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [min_eq_left h₁,min_eq_left h₂,min_eq_left (blend_le hv h₁ h₂)]
  rw [min_eq_right h₁,min_eq_right h₂,min_eq_right (blend_le hv h₁ h₂)]

lemma aligned.max_eq (h : aligned a b c d) (hv : v ∈ Icc (0:ℝ) 1) :
    max (blend v a b) (blend v c d) = blend v (max a c) (max b d) := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [max_eq_right h₁,max_eq_right h₂,max_eq_right (blend_le hv h₁ h₂)]
  rw [max_eq_left h₁,max_eq_left h₂,max_eq_left (blend_le hv h₁ h₂)]

structure Switches (a b c d u : ℝ) : Prop where
  mem : u ∈ Icc (0:ℝ) 1
  left : aligned a (blend u a b) c (blend u c d)
  right : aligned (blend u a b) b (blend u c d) d

theorem switches (a b c d) : Switches a b c d (switch a b c d) := by
  unfold switch
  split
  · rename_i h
    exact ⟨⟨zero_le_one,le_rfl⟩,by simpa [aligned],by simp [aligned,le_total]⟩
  rename_i h
  set v := (a-c)/(a-c-(b-d))
  have ne : a-c-(b-d) ≠ 0 := by grind
  have eq : blend v a b = blend v c d := by unfold blend v; field_simp; ring
  refine ⟨?_,by rw [eq]; unfold aligned; grind,by rw [eq]; unfold aligned; grind⟩
  rcases le_total a c with h'|h'
  · have hd : d < b := by grind
    exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
      (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
  have hd : b < d := by grind
  exact ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩

end
end Shannon
