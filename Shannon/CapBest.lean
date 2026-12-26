module

public import Shannon.CapPair
public import Shannon.CapStart
public import Shannon.CapGain

@[expose] public section

/-!
# A common one-exception coefficient

All the mixed products are valid at the supremum of the feasible
fractions in [0,1/2]. This permits reuse of the same coefficient in a
construction that feeds back into the flag estimates. The initial
lower bound uses the first nine ordinary ranks and the signed edge.
-/
noncomputable section
namespace Shannon.CapFull
open Tensor Target
variable (V : Global cap)

def feasible : Set ℝ := {r | 0 ≤ r ∧ r ≤ 1/2 ∧ CapShell.Layers V r}
def best := sSup (feasible V)

lemma bounded : BddAbove (feasible V) := ⟨1/2,fun _ h => h.2.1⟩

lemma best_box (hi : capacity C3 ≤ 2.24222) (sun : 1.5833 ≤ capacity S2) :
    0.350437 ≤ best V ∧ best V ≤ 1/2 := by
  have h₁ : (0.350437:ℝ) ∈ feasible V :=
    ⟨by norm_num,by norm_num,initial_layers V hi sun⟩
  exact ⟨le_csSup (bounded V) h₁,csSup_le ⟨_,h₁⟩ (fun _ b => b.2.1)⟩

private lemma lipschitz {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    S V y 1 ≤ S V x 1 + (y-x) := by
  have hn := sub_nonneg.mpr hxy
  have m : S V y 1 ≤ S V x 1 + S V (y-x) 0 := by
    apply ordered.combine V
    · intro j
      fin_cases j <;> simp [hx]
    · intro j
      fin_cases j <;> simp [hn]
    intro j
    fin_cases j <;> simp
  refine m.trans (add_le_add_right ?_ _)
  have p : ∀ j, 0 ≤ ![y-x,0] j := by intro j; fin_cases j <;> simp [hn]
  exact (ordered.upper V p).trans (by simp [Fin.sum_univ_two])

theorem best_layers (he : 0 < best V) : CapShell.Layers V (best V) := by
  have hn : (feasible V).Nonempty := by
    by_contra h
    rw [best, Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at he
    exact lt_irrefl _ he
  intro m ρ hρ
  let W := ∑ j, ρ j
  have hw : 0 ≤ W := Finset.sum_nonneg (fun j _ => hρ j)
  have hg : 0 < capacity C3 / 3 :=
    div_pos (zero_lt_one.trans_le (one_le_capacity C3_diag)) (by norm_num)
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := capacity C3 / 3 * W + 1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨r,hr,hl⟩ := exists_lt_of_lt_csSup hn
    (show best V - ε/d < best V from sub_lt_self _ (div_pos hε hd))
  have hr' : r ≤ best V := le_csSup (bounded V) hr
  have hs := lipschitz V (mul_nonneg hr.1 hw) (mul_le_mul_of_nonneg_right hr' hw)
  have h₁ := mul_le_mul_of_nonneg_left hs hg.le
  have h₂ : (best V-r)*d < ε := (lt_div_iff₀ hd).mp (by linarith)
  unfold d at h₂
  have h₃ := hr.2.2 ρ hρ
  change capacity C3/3 * S V (r*W) 1 ≤ _ at h₃
  change capacity C3/3 * S V (best V*W) 1 ≤ _
  linarith only [hr',h₁,h₂,h₃]

end Shannon.CapFull
