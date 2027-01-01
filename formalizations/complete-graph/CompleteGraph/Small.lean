module

public import CompleteGraph.Tilt.Certificate
public import CompleteGraph.SmallBounds

@[expose] public section

/-! # The four- and five-letter lower bounds -/

namespace Shannon.Complete

theorem weighted_twenty_one_twentieths : 1.616010015 < F (21/20) :=
  at_twenty_one_twentieths Tilt.verified

theorem weighted_return : 1.614515114 < F 1.04745 := at_return Tilt.verified

theorem four_tilt : 2.441251209 < k 4 := four_from_tilt Tilt.verified

theorem five_tilt : 2.547802963 < k 5 := five_from_four four_tilt.le

end Shannon.Complete
