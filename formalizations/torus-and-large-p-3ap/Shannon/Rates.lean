module

public import Shannon.CircleRows
public import Shannon.Composite
public import Shannon.ProjectedPrices

@[expose] public section

/-! # From certified profiles to rates -/

namespace Shannon
open Row Row.Settings Alphabet

theorem joint_rate : 0.583100 < @Alphabet.cost joint full := by
  let _ : Policy := joint
  obtain ⟨V,hV⟩ := Prices.exists_at full
  rw [← hV]
  exact Profile.joint_bound (Register.trial Circle.ready secondary_start secondary_suitable
    Circle.combined_short Circle.Torus.rows)

theorem torus_rate : 0.583100 < cT :=
  joint_rate.trans_le (full_torus (p := joint) False.elim)

namespace Row.Composite

theorem rate_of_rows (h : @Register.Rows separate profile.beginSplit false false ∧
    @Register.Rows separate profile.endSplit false true) :
    0.584400 < @Alphabet.cost separate full := by
  let _ : Policy := separate
  obtain ⟨V,hV⟩ := Prices.exists_at full
  rw [← hV]
  exact Profile.split_bound
    (Register.trial ready.1 first_start first_suitable beginSplit_short h.1)
    (Register.trial ready.2 second_start second_suitable endSplit_short h.2) trivial

end Row.Composite
end Shannon
