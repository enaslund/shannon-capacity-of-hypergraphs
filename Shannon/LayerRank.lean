module

public import Shannon.LayerSurvival
public import Shannon.LayerQuotient

@[expose] public section

/-! Equal-rank one-exception systems with arbitrary nonnegative weights. -/

noncomputable section

namespace Shannon.Layer
open Tensor Target Flags
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (V : Global cap) {g : ℝ} (hg : 0 ≤ g) (H : FlagBound V g)
    (G : Model β) (w : β → ℝ) (hw : ∀ i, 0 ≤ w i)

omit [Fintype ι] [DecidableEq ι] in
private lemma diagonal {x y z : ι → Fin 3} (h : ∀ i, C3 (x i) (y i) (z i))
    (e : x = y) : y = z := by
  subst x
  exact funext fun i => (show ∀ a b : Fin 3, C3 a a b → a = b by unfold C3; decide) _ _ (h i)

include hg H hw in
set_option maxHeartbeats 900000 in
private theorem padded (x : β → ι → Fin 3) (a : β → ι) (d : ℕ)
    (inj : Function.Injective x) (pos : ∀ b i, x b i = 2 ↔ i = a b)
    (hr : ∀ b, (ones (x b)).card = d+2)
    (line : ∀ i j k, G.H i j k → ∀ t, C3 (x i t) (x j t) (x k t)) :
    (7*g/8) * ∑ i, w i ≤ G.price V w := by
  let U b := coordinate (ones (x b))
  let W b := adjoin (U b) (axis (a b))
  have sub (b) : U b ≤ W b := le_sup_left
  have hrU (b) : Module.finrank F (U b) = d+2 := (coordinate_rank _).trans (hr b)
  have absent (b) : a b ∉ ones (x b) := by simp [ones,(pos b _).mpr rfl]
  have hrW (b) : Module.finrank F (W b) = d+3 := by
    unfold W U
    rw [adjoin_axis,coordinate_rank,Finset.card_insert_of_notMem (absent _),hr]
  let A := (ι → F) ≃ₗ[F] (ι → F)
  let f (s : A) b := if kept (trial prefixRows s) d (U b) (W b) then (1:ℝ) else 0
  have prob (b) : 7/8 * (Fintype.card A : ℝ) ≤ ∑ s, f s b := by
    apply survival scan (hrU b) (hrW b) (sub b) (LinearMap.proj (a b))
    · intro v hv
      exact hv _ (absent b)
    · exact ⟨axis (a b),Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
        by simp [axis]⟩
  have per (s : A) : g * ∑ b, f s b * w b ≤ G.price V w := by
    let R := trial prefixRows s
    let t := Finset.univ.filter fun b => kept R d (U b) (W b)
    have times (b : t) : ∃ n, Retained R d n (U b.val) (W b.val) :=
      (Finset.mem_filter.mp b.property).2
    choose n hn using times
    let L (b : t) := wordFlag (R (n b)) (x b.val) (a b.val)
    have hL (b : t) : Proper (L b) :=
      proper_at (hrU _) (hrW _) (sub _) (hn b)
    have hre (i j k : t) (h : G.H i.val j.val k.val) :
        (i = j ∧ j = k) ∨ Classified (L i) (L j) (L k) ∨ Classified (L i) (L k) (L j) := by
      have e := line _ _ _ h
      by_cases he : x i.val = x j.val
      · exact Or.inl ⟨Subtype.ext (inj he),Subtype.ext (inj (diagonal e he))⟩
      exact Or.inr (surviving_line (pos _) (pos _) (pos _) e he
        (hr _) (hr _) (hr _) (scan.changed s).nested (hn i) (hn j) (hn k)).2.2
    have bound : g * ∑ i : t, w i.val ≤ cost V G w t :=
      H (block G t) (fun i => w i.val) L (fun i => hw i.val) hL hre
    rw [Finset.sum_coe_sort] at bound
    have e : ∑ b, f s b * w b = ∑ b ∈ t, w b := by
      unfold t
      rw [Finset.sum_filter]
      simp [f,R,ite_mul]
    rw [e,← cost_univ V G w]
    exact bound.trans (cost_mono V G w (Finset.subset_univ _))
  have m : (7/8 * (Fintype.card A : ℝ)) * ∑ b, w b ≤ ∑ s, ∑ b, f s b * w b := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (prob b) (hw b)
  have r := mul_le_mul_of_nonneg_left m hg
  conv_rhs at r => rw [Finset.mul_sum]
  have he := r.trans (Finset.sum_le_sum fun s _ => per s)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card A by positivity)
  linarith only [he]

include hg H hw in
/-- Padding by two common ones handles ranks zero and one as well. -/
theorem rank_bound (x : β → ι → Fin 3) (a : β → ι) (r : ℕ)
    (inj : Function.Injective x) (pos : ∀ b i, x b i = 2 ↔ i = a b)
    (hr : ∀ b, (ones (x b)).card = r)
    (line : ∀ i j k, G.H i j k → ∀ t, C3 (x i t) (x j t) (x k t)) :
    (7*g/8) * ∑ i, w i ≤ G.price V w := by
  let y (b : β) : ι ⊕ Fin 2 → Fin 3 := Sum.elim (x b) (fun _ => 1)
  apply padded V hg H G w hw y (fun b => Sum.inl (a b)) r
  · intro i j h
    exact inj (funext fun k => congrFun h (Sum.inl k))
  · intro b i
    cases i <;> simp [y,pos]
  · intro b
    rw [← hr b]
    simp only [ones, Finset.card_filter,Fintype.sum_sum_type,y]
    simp
  · intro i j k h t
    cases t with
    | inl a => exact line _ _ _ h a
    | inr _ => exact C3_diag _

end Shannon.Layer
