module

public import CompleteGraph.Tilt.Bound
public import CompleteGraph.LogBounds
public import CompleteGraph.Lines.P2441
public import CompleteGraph.Four

@[expose] public section

/-!
# Numerical consequences at four and five letters

The four-letter return works at a continuum of weights. We use the
rational 1.04745, near the maximum of the secant slope certified by
the tilted construction. At five letters a different comparison gives
a much steeper line.
-/

namespace Shannon.Complete
open Real LogBounds

theorem at_twenty_one_twentieths (e : Tilt.Estimate) :
    1.616010015 < F (21/20) := by
  have l := lower 105 100 48790164047000 (by decide +kernel)
  have u := upper 1616010015 1000000000 479960157574000 (by decide +kernel)
  have a := e (21/20) (by norm_num) (by norm_num)
  apply lower_F (by norm_num)
  norm_num at l u a ⊢
  linarith only [l,u,a]

theorem at_return (e : Tilt.Estimate) : 1.614515114 < F 1.04745 := by
  have l := lower 104745 100000 46358638855000 (by decide +kernel)
  have u := upper 1614515114 1000000000 479034672678000 (by decide +kernel)
  have a := e 1.04745 (by norm_num) (by norm_num)
  apply lower_F (by norm_num)
  norm_num at l u a ⊢
  linarith only [l,u,a]

theorem four_from_tilt (e : Tilt.Estimate) : 2.441251209 < k 4 := by
  have g := four_of_binary (by norm_num) (by norm_num : (0:ℝ) < 2.4798537333)
    (at_return e).le (by norm_num) (by norm_num)
  nlinarith [k_pos 4]

theorem at_four : 2.547802963 < F 2.441251209 := by
  have l := lower 2441251209 1000000000 892510698260900 (by decide +kernel)
  have u := upper 2547802963 1000000000 935231404829600 (by decide +kernel)
  have a := Profiles.P2441.lower 2.441251209 (by norm_num)
  apply lower_F (by norm_num)
  norm_num at l u a ⊢
  linarith only [l,u,a]

theorem five_from_four (h : 2.441251209 ≤ k 4) : 2.547802963 < k 5 :=
  at_four.trans_le ((F_mono (k_pos 4).le h).trans (F_step 4))

end Shannon.Complete
