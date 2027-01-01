module

public import TorusNote.Average

@[expose] public section

/-!
## Pullback of the retained integer points

All three points use the same translating integer b. It cancels in
the progression defect and in the step. The approximation cost is
counted twice for each of the grid, the kernel and the pullback.
-/

noncomputable section
namespace TorusNote
open Model Shannon Finset Filter MeasureTheory
open scoped Topology BigOperators Classical

variable {D : Model} {n i : ℕ}

lemma near_ap {s : Finset D.Freq} {ρ α : ℝ} (hρ : 4*α < ρ) (hα : 0 < α)
    {L : Torus n →+ UnitAddTorus s} {t u v : Torus n} (h : t+v = u+u)
    {x y z b : D.G i}
    (hx : ‖proj s i (x-b) - L t‖ < α) (hy : ‖proj s i (y-b) - L u‖ < α)
    (hz : ‖proj s i (z-b) - L v‖ < α) : Near s ρ (2*y-x-z) := by
  let X := proj s i (x-b) - L t
  let Y := proj s i (y-b) - L u
  let Z := proj s i (z-b) - L v
  have he : L t + L v = L u + L u := by rw [← map_add,← map_add,h]
  have e : proj s i (2*y-x-z) = Y+Y-X-Z := by
    unfold X Y Z
    simp only [two_mul,map_sub,map_add]
    calc
      _ = _ + (L t + L v - (L u + L u)) := by rw [he,sub_self,add_zero]
      _ = _ := by abel
  rw [near_iff (by linarith : 0 < ρ),e]
  have h₁ : ‖X‖ < α := hx
  have h₂ : ‖Y‖ < α := hy
  have h₃ : ‖Z‖ < α := hz
  linarith [norm_sub_le (Y+Y-X) Z,norm_sub_le (Y+Y) X,norm_add_le Y Y]

variable {C q : ℕ} {A : Set ℤ} {θ : Torus n} {δ r ρ ζ α : ℝ}
    {s : Finset (cyclic C).Freq} {L : Torus n →+ UnitAddTorus s}

def retained (A : Set ℤ) (V : Finset ((cyclic C).G i)) :=
  (window A i).filter (fun j : ℤ => (j : (cyclic C).G i) ∈ V)

lemma retained_card {V : Finset ((cyclic C).G i)}
    (h : ∀ x ∈ V, 0 < signal C A i x) : V.card ≤ (retained A V).card := by
  have he : V ⊆ (retained A V).image Int.cast := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := signal_preimage (h x hx)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hx⟩,rfl⟩
  exact (card_le_card he).trans card_image_le

def tile (L : Torus n →+ UnitAddTorus s) (α : ℝ) (i : ℕ) (j : ℤ) :=
  {t : Torus n | ‖proj s i j - L t‖ < α}

lemma tile_measurable (hL : Continuous L) (α : ℝ) (i : ℕ) (j : ℤ) :
    MeasurableSet (tile L α i j) :=
  (isOpen_lt (by fun_prop : Continuous (fun t => ‖proj s i j - L t‖))
    (continuous_const (y := α))).measurableSet

lemma pullback_steps (hδ : 0 < δ) (hC : 0 < C) (hCr : 1 < C*r) (hr : 0 < r)
    (hs : StepBound A θ δ) {V : Finset ((cyclic C).G i)}
    (hV : Core (signal C A) (distinguished C θ) r ζ s ρ i V)
    (a : Fin n → s) (ha : ∀ j, (a j).val = rounded C (θ j))
    (hL : ∀ t j, L t (a j) = q • t j) (hα : 0 < α) (hαρ : 4*α < ρ) (hαr : α ≤ r)
    (b : ℤ) :
    SmallSteps q (δ+6*r) (sectionSet (retained A V) (tile L α i) b) := by
  intro t ht u hu v hv he
  obtain ⟨x,hx,hxt⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨y,hy,hyu⟩ := Set.mem_iUnion₂.mp hu
  obtain ⟨z,hz,hzv⟩ := Set.mem_iUnion₂.mp hv
  simp only [tile,Set.mem_ofPred_eq,Int.cast_sub] at hxt hyu hzv
  have hw := near_ap hαρ hα he hxt hyu hzv
  have hpos : 0 < δ+6*r := by positivity
  apply (pi_norm_lt_iff hpos).mpr
  intro j
  let χ := rounded C (θ j) i
  have hstep : ‖χ x-χ y‖ < δ+4*r := core_steps hC hCr hr hs hV
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2 hw j
  have hclose (w : Torus n) (c : (cyclic C).G i) (hc : ‖proj s i (c-b) - L w‖ < α) :
      ‖q • w j - (χ c - χ b)‖ < r := by
    have hh := (pi_norm_lt_iff hα).mp hc (a j)
    change ‖(a j).val i (c-b) - L w (a j)‖ < α at hh
    rw [ha,hL,map_sub] at hh
    rw [norm_sub_rev]
    exact hh.trans_le hαr
  have hh := transfer_norm (hclose _ _ hxt) (hclose _ _ hyu)
    (by rw [sub_sub_sub_cancel_right]; exact hstep : ‖(χ x-χ b)-(χ y-χ b)‖ < δ+4*r)
  rw [Pi.smul_apply,Pi.sub_apply,smul_sub]
  linarith

end TorusNote
