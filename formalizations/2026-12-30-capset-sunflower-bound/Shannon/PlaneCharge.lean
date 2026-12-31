module

public import Shannon.PlaneCost

@[expose] public section

/-!
# Contribution of an attached plane

The full and line images each have probability 3/8. The zero image
has probability 1/16. Taking the supremum over uniform charges sums
the retries and gives the factor (3 + Θ(C₃))/10 after normalization.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E] {G : Model β}
  {L : β → Flag E} {s t : Finset β} {w : β → ℝ} {V : Global cap}
  {X : Flag E} {a b : Form E} {d : ℕ}

def planeRate (V : Global cap) := slope V * (3/10 + capacity C3/10)

lemma planeRate_nonneg (V : Global cap) : 0 ≤ planeRate V :=
  mul_nonneg (slope_nonneg V) (by have := one_le_capacity C3_diag; linarith)

namespace Projection

private lemma average_mass (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (f : System 1 G L s) (P : Form E → Form E → Flag E → Prop) {q : ℝ}
    (p : ∀ X, Dims 1 X → 𝔼 a, 𝔼 b, ind (P a b X) = q) :
    (𝔼 a, 𝔼 b, mass w L s (P a b)) = q * ∑ i ∈ s, w i := by
  simp only [mass,keep,Finset.sum_filter]
  simp_rw [Finset.expect_sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← p _ (f.dims hi),Finset.expect_mul]
  refine mean_eq fun a => ?_
  rw [Finset.expect_mul]
  exact mean_eq fun b => by simp [ind]

private lemma two (h : Dims 1 X) :
    (𝔼 a, 𝔼 b, ind (both a b X)) = 3/8 := by
  have e (a : Form E) : (𝔼 b, ind (both a b X)) = ind (hit a X.2) * (1/2) := by
    by_cases p : hit a X.2
    · simp only [both,p,true_and,cut]
      rw [prob_hit (rank_cut p h.2.2)]
      norm_num [ind]
    simp [both,p,ind]
  simp_rw [e,← Finset.expect_mul,prob_hit h.2.2]
  norm_num

private lemma one (h : Dims 1 X) :
    (𝔼 a, 𝔼 b, ind (first a b X)) = 1/4 := by
  have e (a : Form E) : (𝔼 b, ind (first a b X)) = ind (hit a X.1) * (1/2) := by
    by_cases p : hit a X.1
    · simp only [first,p,true_and,cut]
      rw [prob_miss (rank_cut (p.mono h.1) h.2.2)]
      norm_num [ind]
    simp [first,p,ind]
  simp_rw [e,← Finset.expect_mul,prob_hit h.2.1]
  norm_num

private lemma other (h : Dims 1 X) :
    (𝔼 a, 𝔼 b, ind (second a b X)) = 1/8 := by
  simp only [second,ind_and,← Fintype.expect_mul_expect,prob_miss h.2.2,prob_hit h.2.1]
  norm_num

private lemma zero (h : Dims 1 X) :
    (𝔼 a, 𝔼 b, ind (neither a b X)) = 1/16 := by
  simp only [neither,ind_and,← Fintype.expect_mul_expect,prob_miss h.2.2]
  norm_num

private lemma improve (g : Symm G) (hw : ∀ i, 0 ≤ w i) {q : ℝ} (pay : Charge G L w V q) :
    Charge G L w V (5/4 * planeRate V + q/16) := by
  intro s t f h
  have e := mean_le fun a => mean_le fun b => trial g h f hw pay a b
  simp only [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect,
    average_mass w L s f first (fun _ => one),average_mass w L s f second (fun _ => other),
    average_mass w L s f neither (fun _ => zero),average_mass w L s f both (fun _ => two)] at e
  unfold planeRate
  linarith only [e]

theorem planes (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i) :
    Charge G L w V (planeRate V / den 1) := by
  let C := {q | Charge G L w V q}
  have p : C.Nonempty := ⟨0, fun _ _ _ _ => by
    rw [zero_mul,add_zero]; exact cost_mono V _ _ Finset.subset_union_right⟩
  by_cases b : BddAbove C
  · have top : Charge G L w V (sSup C) := by
      intro s t f h
      have hs : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun _ _ => hw _
      rcases hs.eq_or_lt with e|e
      · rw [← e,mul_zero,add_zero]; exact cost_mono V _ _ Finset.subset_union_right
      rw [← le_sub_iff_add_le',← le_div_iff₀ e]
      exact csSup_le p fun q hq => (le_div_iff₀ e).mpr (le_sub_iff_add_le'.mpr (hq f h))
    have u := le_csSup b (show 5/4*planeRate V+sSup C/16 ∈ C from improve g hw top)
    have r : planeRate V / den 1 ≤ sSup C := by norm_num [den]; linarith
    intro s t f h
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right r
      (Finset.sum_nonneg fun _ _ => hw _))).trans (top f h)
  obtain ⟨q,hq,r⟩ := not_bddAbove_iff.mp b (planeRate V / den 1)
  intro s t f h
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right r.le
    (Finset.sum_nonneg fun _ _ => hw _))).trans (hq f h)

end Projection

theorem Attached.lift_bound (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    {k : ℕ} {r : ℝ}
    (base : ∀ ⦃L : β → Flag E⦄ ⦃s t⦄, System k G L s → Attached G L s t →
      cost V G w t + r / den k * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t))
    (hd : k ≤ d) (f : System d G L s) (h : Attached G L s t) {q : ℝ} (hq : q < r) :
    cost V G w t + q / den d * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t) := by
  induction d, hd using Nat.le_induction generalizing s t L q with
  | base =>
    apply le_trans _ (base f h)
    apply add_le_add le_rfl
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => hw _)
    exact div_le_div_of_nonneg_right hq.le (den_pos k).le
  | succ d _ step =>
    induction s using Finset.strongInductionOn generalizing t with
    | _ s ih =>
    by_cases hp : 0 < ∑ i ∈ s, w i
    swap
    · rw [le_antisymm (not_lt.mp hp) (Finset.sum_nonneg fun _ _ => hw _),mul_zero,add_zero]
      exact cost_mono _ _ _ Finset.subset_union_right
    obtain ⟨y,hy,hy'⟩ := exists_between hq
    obtain ⟨a,sub,ha⟩ := f.row hp hy
    have dx := subset L s (front a)
    have x := step (f.after_cut a dx (fun _ hi => (kept.mp hi).2)) ((h.sub dx).cut a) hy'
    have z := ih _ sub (f.sub sub.1) (h.tail f g a)
    refine (add_le_add le_rfl ha).trans ?_
    rw [← add_assoc]
    exact (add_le_add x le_rfl).trans (z.trans
      (cost_mono _ _ _ (Finset.union_subset (sub.1.trans Finset.subset_union_left)
        (Finset.union_subset_union_left dx))))

theorem Attached.lift_charge (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    {k : ℕ} {r : ℝ}
    (base : ∀ ⦃L : β → Flag E⦄ ⦃s t⦄, System k G L s → Attached G L s t →
      cost V G w t + r / den k * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t))
    (hd : k ≤ d) (f : System d G L s) (h : Attached G L s t) :
    cost V G w t + (r) / den d * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t) := by
  by_cases hp : 0 < ∑ i ∈ s, w i
  swap
  · rw [le_antisymm (not_lt.mp hp) (Finset.sum_nonneg fun _ _ => hw _),mul_zero,add_zero]
    exact cost_mono _ _ _ Finset.subset_union_right
  rw [← le_sub_iff_add_le',← le_div_iff₀ hp,div_le_iff₀ (den_pos d)]
  by_contra! e
  obtain ⟨x,hx,hx'⟩ := exists_between e
  have v := h.lift_bound V g hw base hd f hx'
  rw [← le_sub_iff_add_le',← le_div_iff₀ hp,div_le_iff₀ (den_pos d)] at v
  exact (not_lt.mpr v) hx


theorem Attached.plane_charge (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (f : System (d+1) G L s) (h : Attached G L s t) :
    cost V G w t + planeRate V / den (d+1) * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t) :=
  h.lift_charge V g hw (k := 1) (fun _ _ _ a b => Projection.planes V g hw a b) (by omega) f

end Shannon.Layer.Active
