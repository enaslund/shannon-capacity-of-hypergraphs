module

public import Shannon.TwoArcs

@[expose] public section

/-! # A common partition of both preimages -/

namespace Shannon.Probe.Mask
open Set MeasureTheory Alphabet
noncomputable section

def read (x : UnitAddCircle) := rep 0 (2 • x)

@[fun_prop] lemma read_meas : Measurable read := by unfold read; fun_prop

lemma read_eq {x y} (h : read x = read y) : (2:ℕ) • x = (2:ℕ) • y := by
  simpa only [read,angle_rep] using congrArg angle h

variable (D : Extension)

def free :=
  band (D.l/2+D.e) (D.U/2) ∪
  band (D.e+1) (D.l/2+1) ∪
  band (D.l/2+D.e+1) (D.U/2+1)

def kind : Fin 4 → Set ℝ :=
  ![Ioo (2*D.e) D.l ∪ Ioo (D.l+2*D.e) D.U, Ioo 0 (2*D.e),
    Ioo D.l (D.l+2*D.e), Ioo D.U (D.U+D.e)]

variable {D}
lemma unique (hl : 2*D.e ≤ D.l) {i j} {r : ℝ} (h : r ∈ kind D i) (k : r ∈ kind D j) :
    i = j := by
  have h₁ : D.l+2*D.e ≤ D.U := by unfold Extension.U; linarith [D.short]
  have h₂ := D.he
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (simp [kind] at h k; grind)

lemma free_open (D) : IsOpen (free D) :=
  ((band_open _ _).union (band_open _ _)).union (band_open _ _)

lemma free_volume (hl : 2*D.e ≤ D.l) : volume.real (free D) = (1-3*D.e)/2 := by
  have hu := D.length
  have he := D.he
  have hs : D.l/2+D.e ≤ D.U/2 := by unfold Extension.U; linarith [D.short]
  have dis {a b c d : ℝ} (h : b ≤ c) (h' : d ≤ a+2) :
      Disjoint (band a b) (band c d) := by
    apply disjoint_left.mpr
    rintro _ ⟨r,⟨h₁,h₂⟩,rfl⟩ ⟨s,⟨h₃,h₄⟩,h⟩
    linarith [angle_inj (by linarith) (by linarith) h]
  unfold free
  rw [measureReal_union (disjoint_union_left.mpr
      ⟨dis (by linarith) (by linarith),dis (by linarith) (by linarith)⟩)
       (band_open _ _).measurableSet,measureReal_union
       (dis (by linarith) (by linarith)) (band_open _ _).measurableSet,
       band_volume (by linarith),band_volume (by linarith),band_volume (by linarith),
       max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
  unfold Extension.U
  ring

end
end Shannon.Probe.Mask
