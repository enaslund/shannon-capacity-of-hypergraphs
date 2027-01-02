module

public import Shannon.Primitives

@[expose] public section

namespace Shannon
noncomputable section
open Set MeasureTheory Shape

/-- Maximizing successive readings gives a removable point even when
the last reading identifies two lifts. -/
theorem Shape.remove (p : Shape) (y : ℝ) {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → Pair) (hw : ∀ i, w i ∈ p.region y) :
    ∃ j, ∀ i k, w i + w k = w j + w j → w i = w k := by
  choose u hu he using hw
  have hw' : w = fun i => p.point (u i) := funext fun i => (he i).symm
  rw [hw']
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => (u i).q)
    Finset.univ_nonempty
  have hm' (i) := hm i (Finset.mem_univ i)
  let S := Finset.univ.filter (fun i => (u i).q = (u m).q)
  obtain ⟨j,hj,hz⟩ := Finset.exists_max_image S (fun i => (u i).z)
    ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨j,fun i k e => ?_⟩
  have h := first (hu i) (hu j) (hu k) e
  have h₁ : (u i).q = (u j).q := by linarith [hm' i,hm' k]
  have h₂ : (u k).q = (u j).q := by linarith [hm' i,hm' k]
  have h₃ := second (hu i) (hu j) (hu k) e h₁ h₂
  have hi := hz i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁.trans hj'⟩)
  have hk := hz k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂.trans hj'⟩)
  have hd := doubled (hu i) (hu j) h₁ (by linarith)
  exact add_left_cancel (hd.trans e.symm)

theorem Shape.reducible (p : Shape) (y : ℝ) : Reducible (p.region y) := by
  intro F hF hne
  have : Nonempty F := hne.to_subtype
  obtain ⟨j,hj⟩ := p.remove y (fun i : F => i.val) (fun i => hF i.2)
  exact ⟨j,j.property,fun x hx z hz => hj ⟨x,hx⟩ ⟨z,hz⟩⟩

theorem sqrt_bounds : 1 ≤ 3*Real.sqrt 2/4 ∧ 3*Real.sqrt 2/4 < 5/4 := by
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

def planeShape : Shape where
  b := 3*Real.sqrt 2/4
  a := (4*(3*Real.sqrt 2/4)+2)/7
  L := 1-(4*(3*Real.sqrt 2/4)+2)/7
  ha := by linarith [sqrt_bounds.1]
  ha' := by linarith [sqrt_bounds.2]
  hb := sqrt_bounds.1
  hL := by linarith [sqrt_bounds.2]
  hL' := by linarith [sqrt_bounds.1]

theorem plane_area :
    volume.real (planeShape.region planeShape.top) = (17-6*Real.sqrt 2)/28 := by
  rw [area_full]
  have h (p : Shape) (a : p.a = (4*p.b+2)/7) (L : p.L = 1-p.a) (hb : p.b ≤ 5/4) :
      (R (p.L+p.b)-R p.L)/(4*p.b) + p.G (2-2*p.L)/(16*p.b) =
        (34-8*p.b-9/p.b)/56 := by
    have h₁ := p.ha'
    have h₂ := p.ha
    have h₃ := p.hb
    unfold R G
    rw [max_eq_right (show 0 ≤ p.L + p.b by linarith),
      max_eq_right (show 0 ≤ p.L + p.b - 1 by linarith),
      max_eq_right (show 0 ≤ p.L by linarith),max_eq_left (show p.L-1 ≤ 0 by linarith),
      max_eq_right (show 0 ≤ 2-2*p.L by linarith),max_eq_right (show 0 ≤ 2-2*p.L-p.a by linarith),
      max_eq_right (show 0 ≤ 2-2*p.L-(2-p.a) by linarith),
      max_eq_right (show 0 ≤ 2-2*p.L-(4*p.b-2-p.a) by linarith), L, a]
    field_simp [p.bpos.ne']
    ring
  rw [h planeShape rfl rfl sqrt_bounds.2.le]
  change (34-8*(3*Real.sqrt 2/4)-9/(3*Real.sqrt 2/4))/56 = _
  have : 0 < Real.sqrt 2 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
