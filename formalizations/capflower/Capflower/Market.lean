module

public import Capflower.Normalization
public import Capflower.Parameters
public import Shannon.ParityCost
public import Shannon.TritLine

@[expose] public section

/-!
# A common set of supporting lines

A binary contact has S(x,y) = 1 and a ternary contact has K(a,a,b) = 1.
The only extra variables in this application are the value g of C₃
and the reciprocal of the initial slope of S(t,1).
-/

namespace Shannon.Capflower
open Tensor Target Tangent Axial

abbrev support := Grid.support grid

noncomputable section

/-- The reciprocal of the proposed lower bound. -/
def d (g : ℝ) := (2866 + g⁻¹) * (1 / 4613)

def extra (V : Global cf) (i : ℕ) : ℝ :=
  if i = 3 then V.val cap else if i = 5 then Parity.width V else 1

/-- A counterexample to the rational bound, with all contacts chosen. -/
structure Market extends Panel cf grid tritGrid where
  prices : aux = extra V
  cubeBound : S V (2 * d (V.val cap)^2) (V.val cap * d (V.val cap)^3) ≤ 1

theorem market (V : Global cf) (h : d (V.val cap) * V.val cf ≤ 1) :
    Nonempty Market := by
  obtain ⟨t,ht⟩ := contacts V grid
  obtain ⟨tr,ht'⟩ := tritContacts V tritGrid
  have hg := V.pos cap
  refine ⟨⟨⟨V,t,ht,tr,ht',extra V,?_⟩,rfl,normalize V (by unfold d; positivity) h⟩⟩
  intro i _
  have hl := (one_le_capacity C3_diag).trans (cap_le V)
  unfold extra
  split_ifs <;> constructor <;>
    linarith [cap_upper V,(Parity.width_bounds V).1,(Parity.width_bounds V).2]

variable (M : Market) (b : Book)

lemma Market.gamma : M.Valid b (Price.direct (ref b) 3) (M.V.val cap) := by
  have e := M.direct b 3
  change M.Valid b _ (M.aux 3) at e
  rwa [M.prices,show extra M.V 3 = M.V.val cap from rfl] at e

lemma Market.gammaInv : M.Valid b (Price.inverse (ref b) 3) (M.V.val cap)⁻¹ := by
  have e := M.inverse b 3
  change M.Valid b _ (M.aux 3)⁻¹ at e
  rwa [M.prices,show extra M.V 3 = M.V.val cap from rfl] at e

lemma Market.width : M.Valid b (Price.direct (ref b) 5) (Parity.width M.V) := by
  have e := M.direct b 5
  change M.Valid b _ (M.aux 5) at e
  rwa [M.prices,show extra M.V 5 = Parity.width M.V from rfl] at e

lemma Market.slope : M.Valid b (Price.inverse (ref b) 5) (Parity.width M.V)⁻¹ := by
  have e := M.inverse b 5
  change M.Valid b _ (M.aux 5)⁻¹ at e
  rwa [M.prices,show extra M.V 5 = Parity.width M.V from rfl] at e

def cubePrice (i : ℕ) : Price :=
  let r := (N 2866 + Price.inverse (ref b) 3) * Price.fixed 1 4613
  support b i (N 2 * r^2) (Price.direct (ref b) 3 * r^3)

lemma cubePrice_valid (i : ℕ) : M.Valid b (cubePrice b i) 1 := by
  have r : M.Valid b ((N 2866 + Price.inverse (ref b) 3) * Price.fixed 1 4613)
      (d (M.V.val cap)) := by
    simpa only [d,Nat.cast_one,Nat.cast_ofNat] using
      ((M.num b (by decide : 0 < 2866)).add (M.gammaInv b)).mul
        (M.fixed b (by decide : 0 < 1) (by decide : 0 < 4613))
  exact (((M.two b).mul (r.pow 2)).support ((M.gamma b).mul (r.pow 3)) i).mono M.cubeBound

end
end Shannon.Capflower
