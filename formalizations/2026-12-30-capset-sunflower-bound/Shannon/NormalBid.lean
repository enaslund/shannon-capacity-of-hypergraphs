module

public import Shannon.NormalRate
public import Shannon.AxialPrices

@[expose] public section

/-!
# A certificate for the projected flag contribution

Each point step uses one fixed supporting line. These contacts are
only witnesses, and no optimality of the selected indices is needed.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent Layer.Active

def normalIndex : ℕ → ℕ
  | 0 => 243
  | 1 => 221
  | 2 => 219
  | 3 => 216
  | _ => 215

def normalPoints (b : Book) : ℕ → Price
  | 0 => N 1
  | d+1 => support b (normalIndex d) (N (2^(d+1))) (normalPoints b d)

private lemma points_ok (b : Book) (M : Market) (d : ℕ) :
    M.Valid b (normalPoints b d) (Projective.pt M.V d) := by
  induction d with
  | zero => exact M.one b
  | succ d ih =>
    have v := (M.num b (show 0 < 2^(d+1) by positivity)).support ih (normalIndex d)
    simpa only [normalPoints,Projective.pt,Nat.cast_pow,Nat.cast_ofNat] using v

def normalFactor (b : Book) :=
    Price.fixed 71492831027660830323060148217369157706602 108890357414700308308279874378165827665920
  + Price.direct (ref b) 3 *
      Price.fixed 5524432734775002527124401572408452668018 217780714829400616616559748756331655331840
  + normalPoints b 2 * Price.fixed 17849879010193015710100550168434774890 43556142965880123323311949751266331066368
  + normalPoints b 3 * Price.fixed 34044967847659249790428059642870 21267647932558653966460912964485513216
  + normalPoints b 4 * Price.fixed 57276882111945543122250 40564819207303340847894502572032
  + normalPoints b 5 * Price.fixed 19844960310 75557863725914323419136
  + normalPoints b 6 * Price.fixed 156259530 34359738368

lemma normalFactor_ok (b : Book) (M : Market) :
    M.Valid b (normalFactor b) (2 * Normal.factor M.V 6) := by
  have c0 := M.fixed b (by decide : 0 < 71492831027660830323060148217369157706602)
    (by decide : 0 < 108890357414700308308279874378165827665920)
  have c1 := M.fixed b (by decide : 0 < 5524432734775002527124401572408452668018)
    (by decide : 0 < 217780714829400616616559748756331655331840)
  have c2 := M.fixed b (by decide : 0 < 17849879010193015710100550168434774890)
    (by decide : 0 < 43556142965880123323311949751266331066368)
  have c3 := M.fixed b (by decide : 0 < 34044967847659249790428059642870)
    (by decide : 0 < 21267647932558653966460912964485513216)
  have c4 := M.fixed b (by decide : 0 < 57276882111945543122250)
    (by decide : 0 < 40564819207303340847894502572032)
  have c5 := M.fixed b (by decide : 0 < 19844960310)
    (by decide : 0 < 75557863725914323419136)
  have c6 := M.fixed b (by decide : 0 < 156259530)
    (by decide : 0 < 34359738368)
  have h := c0.add ((M.gamma b).mul c1)
  have h := h.add ((points_ok b M 2).mul c2)
  have h := h.add ((points_ok b M 3).mul c3)
  have h := h.add ((points_ok b M 4).mul c4)
  have h := h.add ((points_ok b M 5).mul c5)
  have h := h.add ((points_ok b M 6).mul c6)
  unfold normalFactor
  convert h using 1
  norm_num [Normal.factor]
  ring

end Shannon.Axial.Axes
