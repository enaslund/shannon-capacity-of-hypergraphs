module

public import Shannon.Points
public import Shannon.Region

@[expose] public section

/-!
# The binary hyperplane recursion

Prepend a bit to a point. The points with head one are independent,
and those with head zero carry the full point system in one lower
dimension. Every proper crossing has precisely two heads equal to one.
-/

noncomputable section
namespace Shannon.Target.Points

open Tensor Flags Region

private def outside (m : ℕ) : Graph :=
  ⟨⟨Fin m → F,fun x y z => x = y ∧ y = z,fun _ => ⟨rfl,rfl⟩,fun _ => 1⟩,
    0,zero_lt_one⟩

private def push {m : ℕ} (a : F) (x : Fin m → F) : Fin (m+1) → F := Fin.cons a x

private lemma head {m : ℕ} (a : F) (x : Fin m → F) : push a x 0 = a := by
  simp [push]

private lemma tail {m : ℕ} (a : F) (x : Fin m → F) (i : Fin m) :
    push a x i.succ = x i := by simp [push]

private lemma inj {m : ℕ} (a : F) : Function.Injective (@push m a) := by
  intro x y h
  funext i
  simpa only [tail] using congrFun h i.succ

private def ambient (m : ℕ) (t : ℝ) : Host (Fin (m+1) → F) :=
  ⟨(model (m+1)).H,w (m+1) t⟩

variable (V : Global cap) {m : ℕ} {t : ℝ}

private lemma first_part (m : ℕ) (t : ℝ) :
    Has V (ambient m t) (fun x => x 0 = 1) (2^m) := by
  have hc : IsCode (outside m).val.H
      (fun i : Fin m → F => fun _ : Fin 1 => i) := fun _ _ _ h => h 0
  have hv := V.code_bound _ (by decide : 0 < 1) _ hc
  refine ⟨by positivity,outside m,?_,⟨push 1,head 1,?_,?_⟩⟩
  · simpa [outside,Fintype.card_fun,Flags.F,ZMod.card] using hv
  · intro i j k h
    rcases h with ⟨h₁,h₂⟩|he
    · exact ⟨inj 1 h₁,inj 1 h₂⟩
    · have hh := congrFun he 0
      simp only [Pi.add_apply,Pi.zero_apply] at hh
      exact (show (1:F)+1+1 ≠ 0 by decide) hh |>.elim
  · intro i
    have hn : push 1 i ≠ 0 := fun h => one_ne_zero ((head 1 i).symm.trans (congrFun h 0))
    simp [ambient,w,hn,outside]

private lemma second_part (hm : 0 < m) (ht : 0 ≤ t) :
    Has V (ambient m t) (fun x => x 0 = 0) (price V m t) := by
  refine ⟨zero_lt_one.trans_le (at_least_one V hm _),(model m).graph _ (w_pos hm t),
    ((model m).eq V (w_pos hm t)).le,⟨push 0,head 0,?_,?_⟩⟩
  · intro i j k h
    rcases h with ⟨h₁,h₂⟩|he
    · exact .inl ⟨inj 0 h₁,inj 0 h₂⟩
    · refine .inr ?_
      funext l
      exact congrFun he l.succ
  · intro i
    change (Fin m → F) at i
    have hz : push 0 (0 : Fin m → F) = 0 := by
      funext j
      cases j using Fin.cases with
      | zero => exact head _ _
      | succ j => exact tail _ _ _
    have he : push 0 i = 0 ↔ i = 0 := by
      rw [← hz]
      exact (inj 0).eq_iff
    change w (m+1) t (push 0 i) = ((w m t i).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (by unfold w; split <;> positivity)]
    simp only [w,he]

private def label : Fin 2 → F := ![1,0]

private lemma crossing : ∀ i j k : Fin 2,
    ((label i = label j ∧ label j = label k) ∨ label i + label j + label k = 0) →
    S2 i j k := by unfold S2; decide +kernel

private theorem split_price (hm : 0 < m) (ht : 0 ≤ t) :
    S V (2^m) (price V m t) ≤ price V (m+1) t := by
  have hz := second_part V hm ht
  have H : Has V (ambient m t) (fun _ => True) (gate V true (2^m) (price V m t)) := by
    refine Region.pair (first_part V m t) hz (fun _ _ => trivial) (fun _ _ => trivial) ?_
    have key (i : Fin 2) (x : Fin (m+1) → F)
        (h : ![fun z : Fin (m+1) → F => z 0 = 1,fun z => z 0 = 0] i x) :
        x 0 = label i := by fin_cases i <;> exact h
    intro i j k x y z hx hy hz' h
    change S2 i j k
    apply crossing
    rw [← key _ _ hx,← key _ _ hy,← key _ _ hz']
    rcases h with ⟨h₁,h₂⟩|he
    · exact .inl ⟨congrFun h₁ 0,congrFun h₂ 0⟩
    · exact .inr (congrFun he 0)
  rw [ordered_value V _ _ hz.pos]
  unfold price
  rw [(model (m+1)).eq V (w_pos (by omega) t)]
  refine H.bound _ id (fun _ _ _ _ _ _ h => h) ?_
  intro x _
  change ((w (m+1) t x).toNNReal : ℝ) = w (m+1) t x
  exact Real.coe_toNNReal _ (by unfold w; split <;> positivity)

theorem hyperplane (hm : 0 < m) (ht : 0 ≤ t) :
    S V 1 (price V m t / 2^m) / 2 ≤ price V (m+1) t / 2^(m+1) := by
  have hp : (0:ℝ) < 2^m := by positivity
  have h := ordered.scale V ![1,price V m t / 2^m] hp.le
  have eq : (fun i => (2:ℝ)^m * ![1,price V m t / 2^m] i) = ![2^m,price V m t] := by
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ _ hp.ne']
  rw [eq] at h
  have he : 2^m * S V 1 (price V m t / 2^m) ≤ price V (m+1) t :=
    h.ge.trans (split_price V hm ht)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^(m+1)),pow_succ]
  linarith

/-- Iterate the same normalized update starting in dimension three. -/
theorem iterate (hm : 3 ≤ m) (ht : 0 ≤ t) {u : ℝ} (hu : 0 ≤ u)
    (h : u ≤ price V 3 t / 8) :
    (fun x => S V 1 x / 2)^[m-3] u ≤ price V m t / 2^m := by
  have aux : 0 ≤ (fun x => S V 1 x / 2)^[m-3] u ∧
      (fun x => S V 1 x / 2)^[m-3] u ≤ price V m t / 2^m := by
    induction m,hm using Nat.le_induction with
    | base => norm_num [hu,h]
    | succ m hm ih =>
      rw [show m+1-3 = (m-3)+1 by omega,Function.iterate_succ_apply']
      exact ⟨div_nonneg (ordered.nonneg V _) (by norm_num),
        (div_le_div_of_nonneg_right (S_mono V 1 zero_le_one ih.1 (ih.1.trans ih.2) ih.2)
          (by norm_num)).trans (hyperplane V (by omega) ht)⟩
  exact aux.2

end Shannon.Target.Points
end
