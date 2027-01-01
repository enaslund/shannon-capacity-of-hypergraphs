module

public import CompleteGraph.Finite.Sound
public import CompleteGraph.Finite.K10
public import CompleteGraph.Finite.K11
public import CompleteGraph.Finite.K12
public import CompleteGraph.Finite.K13
public import CompleteGraph.Finite.K14
public import CompleteGraph.Finite.K15
public import CompleteGraph.Finite.K16
public import CompleteGraph.Finite.K17
public import CompleteGraph.Finite.K18
public import CompleteGraph.Finite.K19
public import CompleteGraph.Finite.K20
public import CompleteGraph.Finite.K21
public import CompleteGraph.Finite.K22
public import CompleteGraph.Finite.K23
public import CompleteGraph.Finite.K24
public import CompleteGraph.Finite.K25

@[expose] public section

/-! Small complete alphabets, using scripts/make_finite.py for the certificates. -/

namespace Shannon.Complete
open FiniteColumns

theorem upper_10 : k 10 < 6.607452135084 := by
  have h := sound K10.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_11 : k 11 < 6.901144519169 := by
  have h := sound K11.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_12 : k 12 < 7.173195086806 := by
  have h := sound K12.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_13 : k 13 < 7.419695310537 := by
  have h := sound K13.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_14 : k 14 < 7.648269150939 := by
  have h := sound K14.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_15 : k 15 < 7.864810371021 := by
  have h := sound K15.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_16 : k 16 < 8.070232088962 := by
  have h := sound K16.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_17 : k 17 < 8.269322245022 := by
  have h := sound K17.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_18 : k 18 < 8.459204826362 := by
  have h := sound K18.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_19 : k 19 < 8.640206184333 := by
  have h := sound K19.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_20 : k 20 < 8.812886447705 := by
  have h := sound K20.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_21 : k 21 < 8.978168987368 := by
  have h := sound K21.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_22 : k 22 < 9.137316385945 := by
  have h := sound K22.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_23 : k 23 < 9.295074894648 := by
  have h := sound K23.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_24 : k 24 < 9.450699334390 := by
  have h := sound K24.verified
  norm_num [output] at h ⊢
  exact h

theorem upper_25 : k 25 < 9.596984529698 := by
  have h := sound K25.verified
  norm_num [output] at h ⊢
  exact h

end Shannon.Complete
