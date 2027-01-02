module

public import Shannon.Table
public import Shannon.PlaneCheck

@[expose] public section

namespace Shannon.Row.Plane.Ledger
open Set

def seed (T : Ledger) (p b : Bool) (i : ℕ) := T.give p b (start i) (lo b i) - 5100

/-- Smooth the change in the lower limit of integration with
a quadratic upper cap on the entries near that change. -/
def candidate (T : Ledger) (p b : Bool) (i : ℕ) :=
  let r := T.seed p b i
  let j := i-135+(135-i)
  if b then r else min r (T.seed p b 135 + 2675000*i + 12500*(j*j) - 361125000)

noncomputable section
variable [regime : Policy] {V : Prices} {T U : Ledger} {p b : Bool} {A : Table}

theorem lower (hv : Available V p)
    (h : bare.linked T p b = true) (g : T.linked U p b = true)
    (hn : A.n = 400) (ha : U.approves p b A.w = true) {x : ℝ} (hx : -0.5 ≤ x) :
    A.spline.val x ≤ testPrice V backing b x := by
  obtain ⟨hu,hn'⟩ := linked_check g
  have F := backing_funded hv h g
  have piece (y : ℝ) (hy : y ∈ Icc (-0.5:ℝ) 0.5) :
      A.spline.val y ≤ testPrice V backing b y := by
    obtain ⟨i,hi,v,hv,rfl⟩ := A.spline.segment hy
    rw [A.spline.piece hi hv,show A.spline.n = 400 from hn]
    exact F.chord hu hn' ha (hi.trans_eq hn) hv
  rcases le_total x 0.5 with h|h'
  · exact piece _ ⟨hx,h⟩
  rw [A.spline.right h',← A.spline.right (le_refl 0.5)]
  exact (piece _ (by norm_num)).trans (test_mono V backing_mono b h')

end
end Shannon.Row.Plane.Ledger
