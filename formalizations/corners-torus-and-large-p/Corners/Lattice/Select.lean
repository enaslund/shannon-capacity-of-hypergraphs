module

public import Corners.Lattice.Average

/-! # A lattice with many triangles and a separated finite subgroup -/

@[expose] public section
noncomputable section
namespace Corners.Lattice
open MeasureTheory MeasureTheory.Measure Set Ball Real
open scoped ENNReal

lemma choose_section {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [IsProbabilityMeasure (volume : Measure Y)]
    {E : Set (X × Y)} (hE : MeasurableSet E) (fE : volume E ≠ ⊤) :
    ∃ y, volume.real E ≤ volume.real ((fun x => (x,y)) ⁻¹' E) := by
  have hm := hE.preimage (measurable_swap (α := Y))
  have hf := measurePreserving_swap (μ := (volume : Measure Y)) (ν := (volume : Measure X))
  have eq := hf.measure_preimage hE.nullMeasurableSet
  have hn := eq.trans_ne fE
  obtain ⟨y,hy⟩ := exists_integral_le (Measure.integrable_measure_prodMk_left hm hn)
  simp only [measureReal_def] at hy
  rw [integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
    (Measure.ae_measure_lt_top hm hn), ← Measure.prod_apply hm,eq] at hy
  exact ⟨y,hy⟩

variable {n M : ℕ} {R D P : ℝ} {G : Type*} [Fintype G]

def forbidden (R D P : ℝ) (M : ℕ) (a : G → Torus (n+1)) :=
  ⋃ i, bad (R/P) D M (0 : Vec (n+1)) (a i)

def survivors (R P : ℝ) (hD : 0 < D) (M : ℕ) (a : G → Torus (n+1)) :
    Set ((Vec (n+1) × Vec (n+1)) × Torus n) :=
  {z | z.1 ∈ triangles (n+1) R (width (n+1)) ∧ z.2 ∉ forbidden R D P M a ∧
    Alone R hD (slope M z.2) z.1.1 ∧ Alone R hD (slope M z.2) z.1.2 ∧
    Alone R hD (slope M z.2) (z.1.1+z.1.2)}

attribute [local irreducible] Alone

variable {a : G → Torus (n+1)}

lemma survivors_meas (R P : ℝ) (hD : 0 < D) (hM : 0 < M) (ha : ∀ i, M • a i = 0) :
    MeasurableSet (survivors R P hD M a) := by
  have h := alone_meas (n := n) R hD
  have b : MeasurableSet (forbidden R D P M a) :=
    MeasurableSet.iUnion fun i => bad_meas hM (ha i) _ _ _
  have f : Measurable (fun p : (Vec (n+1) × Vec (n+1)) × Torus n => slope M p.2) :=
    (slope_meas M n).comp measurable_snd
  exact (triangles_meas.preimage measurable_fst).inter ((b.compl.preimage measurable_snd).inter
    ((h.preimage (f.prodMk measurable_fst.fst)).inter
      ((h.preimage (f.prodMk measurable_fst.snd)).inter
        (h.preimage (f.prodMk (measurable_fst.fst.add measurable_fst.snd))))))

omit [Fintype G] in
lemma survivors_fin (R P : ℝ) (hD : 0 < D) (M : ℕ) (a : G → Torus (n+1)) :
    volume (survivors R P hD M a) ≠ ⊤ := by
  refine ne_of_lt ((measure_mono (show survivors R P hD M a ⊆
    triangles (n+1) R (width (n+1)) ×ˢ univ from fun _ h => ⟨h.1,mem_univ _⟩)).trans_lt ?_)
  rw [Measure.volume_eq_prod,Measure.prod_prod,measure_univ,mul_one]
  exact triangles_fin.lt_top

theorem retained (hD : 0 < D) (hR : 0 < R) (hr : 2*R < 1) (hP : 1 ≤ P)
    (hM : 0 < M) (hc : Fintype.card G = M) (ha : ∀ i, M • a i = 0)
    (h : vol (n+1) (R+D) ≤ 2*D/15) (k : M*vol (n+1) (R/P+D) ≤ 2*D/15) :
    volume.real (triangles (n+1) R (width (n+1))) * (7/15) ≤
      volume.real (survivors R P hD M a) := by
  refine fiber_lower (survivors_meas _ _ _ hM ha) (survivors_fin _ _ _ _ _) triangles_meas ?_
  rintro ⟨x,y⟩ ht
  let F (z : Vec (n+1)) := {θ : Torus n | ¬Alone R hD (slope M θ) z}
  have f (z) (hz : z ∈ disk (n+1) R) : volume.real (F z) ≤ 2/15 := by
    have u : F z ⊆ bad R D M z 0 := fun _ e => Classical.byContradiction fun l => e (avoid_alone hD hr hz l)
    apply (measureReal_mono u).trans
    apply le_of_mul_le_mul_left _ hD
    exact (failure hD hR hr hM z (smul_zero M)).trans (by linarith)
  have b : volume.real (forbidden R D P M a) ≤ 2/15 := by
    have hp : 0 < P := by linarith
    have u := div_le_self hR.le hP
    apply le_of_mul_le_mul_left _ hD
    apply (mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le
      (μ := volume) (fun i => bad (R/P) D M (0 : Vec (n+1)) (a i))) hD.le).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum fun i _ => failure hD (by positivity : 0 < R/P)
      (by linarith) hM 0 (ha i)).trans
    rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
    linarith
  let E := Prod.mk (x,y) ⁻¹' survivors R P hD M a
  have sub : (univ : Set (Torus n)) ⊆ E ∪ ((forbidden R D P M a ∪ F x) ∪ (F y ∪ F (x+y))) := by
    intro θ _
    by_cases h₀ : θ ∈ forbidden R D P M a
    · exact Or.inr (Or.inl (Or.inl h₀))
    by_cases hx : Alone R hD (slope M θ) x
    · by_cases hy : Alone R hD (slope M θ) y
      · by_cases hz : Alone R hD (slope M θ) (x+y)
        · exact Or.inl ⟨ht,h₀,hx,hy,hz⟩
        · exact Or.inr (Or.inr (Or.inr hz))
      · exact Or.inr (Or.inr (Or.inl hy))
    · exact Or.inr (Or.inl (Or.inr hx))
  have H := (measureReal_mono (μ := volume) sub).trans (measureReal_union_le _ _)
  rw [probReal_univ] at H
  have H' := (measureReal_union_le (μ := volume) (forbidden R D P M a ∪ F x) (F y ∪ F (x+y))).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add b (f x ht.1.2)))
      ((measureReal_union_le _ _).trans (add_le_add (f y ht.2.1.2) (f (x+y) ht.2.2.2))))
  change 7/15 ≤ volume.real E
  linarith

def keep (R : ℝ) (hD : 0 < D) (θ : Vec n) : Set (Vec (n+1)) :=
  {x | x ∈ rim (n+1) R (width (n+1)) ∧ Alone R hD θ x}

lemma keep_meas (R : ℝ) (hD : 0 < D) (θ : Vec n) : MeasurableSet (keep R hD θ) :=
  rim_meas.inter ((alone_meas R hD).preimage (measurable_const.prodMk measurable_id))

theorem select (hn : 0 < n) (hM : 0 < M) (hc : Fintype.card G = M)
    (ha : ∀ i, M • a i = 0) (hP : 1 ≤ P) (he : P^(n+1) = M) :
    ∃ R D : ℝ, ∃ hD : 0 < D, ∃ θ : Vec n, 0 < R ∧ D = 8 * vol (n+1) R ∧
      (∀ i y, y ∈ disk (n+1) (R/P) → project _ (shear hD θ y) = a i → y = 0) ∧
      let A := keep R hD θ
      D^2 * (ballRatio (n+1) / 256) ≤ volume.real (sumsIn A A A) := by
  obtain ⟨R,hR,hr,hm,l,k⟩ := parameters (by omega) hP he
  let D := 8*vol (n+1) R
  have hv := vol_pos (Nat.succ_pos n) hR
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨θ,hθ⟩ := choose_section (survivors_meas R P hD hM ha) (survivors_fin _ _ _ _ _)
  let B := (fun z => (z,θ)) ⁻¹' survivors R P hD M a
  have u := beta_pos
  have w : 0 < ballRatio (n+1) :=
    lt_of_lt_of_le (by positivity) (ratio_bounds (d := n+1) (by omega)).1
  have b : D^2 * (ballRatio (n+1) / 256) ≤ volume.real B := by
    apply le_trans _ ((retained hD hR hr hP hM hc ha l k).trans hθ)
    apply le_trans _ (mul_le_mul_of_nonneg_right (triangles_lower (d := n+1) (by omega) hR)
      (by norm_num : (0:ℝ) ≤ 7/15))
    unfold D
    linarith only [show 0 < vol (n+1) R ^ 2 * ballRatio (n+1) by positivity]
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero (μ := volume) (s := B)
    (fun hm => by rw [measureReal_def,hm,ENNReal.toReal_zero] at b
                  exact (not_lt_of_ge b) (by positivity))
  let A := keep R hD (slope M θ)
  refine ⟨R,D,hD,slope M θ,hR,rfl,?_,b.trans (measureReal_mono ?_ ?_)⟩
  · intro i y hy
    apply avoid_small hD hM (ha i)
      ((mul_le_mul_of_nonneg_left (div_le_self hR.le hP) (Nat.cast_nonneg M)).trans_lt hm) _ hy
    exact fun e => hz.2.1 (mem_iUnion.mpr ⟨i,e⟩)
  · exact fun z h => ⟨⟨h.1.1,h.2.2.1⟩,⟨h.1.2.1,h.2.2.2.1⟩,⟨h.1.2.2,h.2.2.2.2⟩⟩
  · exact ne_of_lt ((measure_mono (show sumsIn A A A ⊆ triangles (n+1) R (width (n+1))
      from fun _ h => ⟨h.1.1,h.2.1.1,h.2.2.1⟩)).trans_lt triangles_fin.lt_top)

end Corners.Lattice
