module

public import CompleteGraph.Arms.Certificate

@[expose] public section

/-!
# The small-alphabet matrix bounds

The witnesses are fixed-point integers for the seven prices specified
in Arms/Certificate.lean. The kernel checks all inequalities.
-/

namespace Shannon.Complete
open Arms.Numeric

theorem upper_four : k 4 < 3.494075659390222 := by
  have h := Arms.Numeric.check 4 34422754320200000 106677966709511826 55997311283098700
    70919015047336542 153551139876101915 125106886556735026 349407565939022200 (by decide +kernel)
  norm_num [asReal,scale] at h ⊢
  exact h

theorem upper_five : k 5 < 4.155876207173069 := by
  have h := Arms.Numeric.check 5 36907871661700000 127108212521727296 74356242505329400
    75241161405116116 181769771219377558 142452328626136795 415587620717306900 (by decide +kernel)
  norm_num [asReal,scale] at h ⊢
  exact h

theorem upper_six : k 6 < 4.755081724803428 := by
  have h := Arms.Numeric.check 6 38840046182800000 144861274662480033 91995141376442367
    77678937691147127 205609790681458347 155921388297971495 475508172480342800 (by decide +kernel)
  norm_num [asReal,scale] at h ⊢
  exact h

theorem upper_seven : k 7 < 5.302393540636391 := by
  have h := Arms.Numeric.check 7 40344401861100000 160485501762337094 108534517764863501
    79095972447468469 226139776037540066 166815833005314993 530239354063639100 (by decide +kernel)
  norm_num [asReal,scale] at h ⊢
  exact h

theorem upper_eight : k 8 < 5.806769841224131 := by
  have h := Arms.Numeric.check 8 41515193823700000 174376850897833665 123780674617736906
    79931698349793372 244026876249663539 175902445089187113 580676984122413100 (by decide +kernel)
  norm_num [asReal,scale] at h ⊢
  exact h

theorem upper_nine : k 9 < 6.275475648965431 := by
  have h := Arms.Numeric.check 9 42429910511000000 186837604774933153 137701763555617183
    80423820209852177 259754978080608734 183664928277706594 627547564896543100 (by decide +kernel)
  norm_num [asReal,scale] at h ⊢
  exact h

end Shannon.Complete
