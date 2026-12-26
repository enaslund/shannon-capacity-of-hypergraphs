module

public import Shannon.ActiveThree
public import Shannon.RareNodes

@[expose] public section

/-!
# The three concrete selectors for the prescribed-row proof

This discharges the geometric hypotheses of the scalar calculation.
The unrestricted fraction in a zero fiber can be supplied by an earlier
application of the same selector.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical
attribute [local instance] Shannon.Layer.maps
set_option backward.isDefEq.respectTransparency false

variable {V : Global cap} {E : Type} [AddCommGroup E] [Module F E] [Finite E]

theorem rare {t : ℝ} (ht : Uniform E V 1 t) :
    let b := Points.price V 3 0/64 + K V (3/32+Points.price V 5 0/2048) (5/32) (1/256)
    Select V E 1 (3/4+3*(1/8)/8-(1/8)^2/8)
      (A V (7/64) b b + Points.price V 6 t /4096) := by
  intro b
  refine ⟨Rows 6 E,inferInstance,inferInstance,Rare.selector,Rare.marginal,?_⟩
  intro β G L s w h hw
  exact Mass.mono (Rare.result h hw ht)
    (Q := fun a X => Rare.selector a X.2) (fun _ _ hi => Rare.allowed (h.dims hi))

theorem context (V : Global cap) (E : Type) [AddCommGroup E] [Module F E] [Finite E] :
    Ctx V E where
  seven := seven V E
  returns := fun hg ht => returns hg ht
  rare := fun ht => rare ht

end Shannon.Layer.Active

