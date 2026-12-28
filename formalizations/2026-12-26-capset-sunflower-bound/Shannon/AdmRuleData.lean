module

public import Shannon.AdmRules

@[expose] public section

/-!
# Checked trees used by the two-arm certificate

The larger products include three signed factors or a second even
factor. Each tree is checked once, independently of the lower forms
and the particular contacts used to evaluate it.
-/

namespace Shannon.Adm.Partition.Certificate

set_option maxHeartbeats 80000000
set_option Elab.async false

def double_6 : Rule :=
  .double (.tri 8 (.leaf 1) (.tri 6 (.leaf 65) (.tri 4 (.quad 2 (.tri 0 (.leaf 0) (.leaf 3) (.leaf
    2)) (.tri 1 (.leaf 64) (.leaf 67) (.leaf 66)) (.leaf 129) (.leaf 256)) (.tri 3 (.leaf 192)
    (.leaf 195) (.leaf 194)) (.leaf 256)) (.tri 5 (.leaf 0) (.leaf 3) (.leaf 2))) (.pair false 0
    (.tri 7 (.leaf 64) (.leaf 67) (.leaf 66)) (.leaf 193)))
    (by decide +kernel)

def double_14 : Rule :=
  .double (.quad 1 (.leaf 64) (.leaf 65) (.leaf 66) (.quad 0 (.leaf 4) (.leaf 67) (.leaf 132) (.leaf
    196)))
    (by decide +kernel)

def double_15 : Rule :=
  .double (.quad 7 (.leaf 1) (.leaf 64) (.tri 6 (.leaf 65) (.quad 5 (.tri 0 (.leaf 0) (.leaf 128)
    (.leaf 256)) (.leaf 129) (.tri 2 (.leaf 2) (.tri 1 (.leaf 66) (.leaf 130) (.leaf 256)) (.leaf
    256)) (.tri 4 (.leaf 3) (.tri 3 (.leaf 67) (.leaf 131) (.leaf 256)) (.leaf 256))) (.leaf 256))
    (.leaf 256))
    (by decide +kernel)

def double_23 : Rule :=
  .double (.tri 8 (.leaf 64) (.tri 6 (.leaf 65) (.tri 4 (.quad 2 (.tri 0 (.leaf 0) (.leaf 192)
    (.leaf 128)) (.tri 1 (.leaf 1) (.leaf 193) (.leaf 129)) (.leaf 66) (.leaf 256)) (.tri 3 (.leaf
    3) (.leaf 195) (.leaf 131)) (.leaf 256)) (.tri 5 (.leaf 0) (.leaf 192) (.leaf 128))) (.pair
    false 0 (.leaf 67) (.tri 7 (.leaf 1) (.leaf 193) (.leaf 129))))
    (by decide +kernel)

def double_24 : Rule :=
  .double (.tri 4 (.tri 2 (.pair false 0 (.leaf 1) (.leaf 64)) (.tri 1 (.pair false 0 (.leaf 0)
    (.tri 0 (.leaf 65) (.leaf 129) (.leaf 256))) (.pair false 0 (.leaf 2) (.leaf 128)) (.leaf 256))
    (.leaf 256)) (.tri 3 (.leaf 67) (.leaf 131) (.leaf 256)) (.leaf 256))
    (by decide +kernel)

def double_25 : Rule :=
  .double (.tri 3 (.pair false 0 (.leaf 64) (.leaf 65)) (.tri 2 (.pair false 0 (.leaf 0) (.pair
    false 0 (.leaf 1) (.leaf 67))) (.tri 1 (.pair false 0 (.leaf 3) (.leaf 128)) (.tri 0 (.leaf 129)
    (.leaf 130) (.leaf 256)) (.leaf 256)) (.leaf 256)) (.leaf 3))
    (by decide +kernel)

def double_26 : Rule :=
  .double (.tri 4 (.leaf 65) (.tri 3 (.leaf 64) (.tri 2 (.pair false 0 (.leaf 0) (.pair false 0
    (.leaf 1) (.leaf 67))) (.tri 1 (.pair false 0 (.leaf 3) (.leaf 128)) (.tri 0 (.leaf 129) (.leaf
    130) (.leaf 256)) (.leaf 256)) (.leaf 256)) (.pair false 0 (.leaf 3) (.leaf 66))) (.leaf 3))
    (by decide +kernel)

def double_27 : Rule :=
  .double (.tri 2 (.tri 1 (.leaf 0) (.pair false 0 (.leaf 129) (.leaf 192)) (.tri 0 (.pair false 0
    (.leaf 1) (.leaf 128)) (.leaf 193) (.pair false 0 (.leaf 2) (.leaf 129)))) (.leaf 131) (.leaf
    256))
    (by decide +kernel)

def double_28 : Rule :=
  .double (.quad 3 (.leaf 64) (.leaf 65) (.pair false 0 (.leaf 3) (.leaf 66)) (.tri 2 (.pair false 0
    (.leaf 0) (.pair false 0 (.leaf 1) (.leaf 67))) (.tri 1 (.pair false 0 (.leaf 3) (.leaf 128))
    (.tri 0 (.leaf 129) (.leaf 130) (.leaf 256)) (.leaf 256)) (.leaf 256)))
    (by decide +kernel)

def double_30 : Rule :=
  .double (.tri 5 (.leaf 1) (.tri 1 (.leaf 193) (.tri 0 (.pair false 0 (.leaf 3) (.leaf 128)) (.leaf
    195) (.leaf 130)) (.leaf 256)) (.tri 4 (.pair false 0 (.tri 2 (.leaf 0) (.leaf 2) (.leaf 256))
    (.leaf 129)) (.tri 3 (.leaf 192) (.leaf 194) (.leaf 256)) (.leaf 131)))
    (by decide +kernel)

def double_31 : Rule :=
  .double (.tri 5 (.leaf 0) (.tri 4 (.leaf 1) (.tri 1 (.leaf 256) (.tri 0 (.pair false 0 (.leaf 3)
    (.leaf 128)) (.leaf 195) (.leaf 130)) (.leaf 256)) (.tri 3 (.pair false 0 (.leaf 2) (.leaf 129))
    (.tri 2 (.leaf 192) (.leaf 194) (.leaf 256)) (.leaf 131))) (.leaf 256))
    (by decide +kernel)

def even_18 : Rule :=
  .even (.pair true 5 (.pair true 1 (.pair true 0 (.leaf 197) (.leaf 196)) (.leaf 193)) (.pair true
    4 (.pair true 2 (.pair false 0 (.leaf 69) (.leaf 5)) (.pair false 0 (.leaf 65) (.pair false 0
    (.leaf 4) (.leaf 128)))) (.pair false 0 (.pair true 3 (.leaf 68) (.leaf 64)) (.leaf 1))))
    (by decide +kernel)

def even_20 : Rule :=
  .even (.pair true 8 (.pair true 1 (.pair true 0 (.leaf 197) (.leaf 196)) (.leaf 193)) (.tri 7
    (.leaf 0) (.pair true 4 (.pair true 2 (.pair false 0 (.leaf 69) (.leaf 5)) (.pair false 0 (.leaf
    65) (.pair false 0 (.leaf 4) (.leaf 128)))) (.pair false 0 (.pair true 3 (.leaf 68) (.leaf 64))
    (.leaf 1))) (.pair true 6 (.pair true 5 (.leaf 69) (.leaf 68)) (.leaf 65))))
    (by decide +kernel)

def even_21 : Rule :=
  .even (.pair true 3 (.leaf 205) (.tri 2 (.leaf 64) (.tri 1 (.pair false 0 (.leaf 65) (.leaf 12))
    (.pair true 0 (.pair false 0 (.leaf 69) (.leaf 140)) (.pair false 0 (.leaf 68) (.leaf 13)))
    (.leaf 73)) (.pair false 0 (.leaf 13) (.leaf 72))))
    (by decide +kernel)

def even_31 : Rule :=
  .even (.tri 5 (.tri 3 (.leaf 64) (.tri 1 (.pair false 0 (.leaf 3) (.leaf 68)) (.tri 0 (.pair false
    0 (.pair false 0 (.leaf 4) (.leaf 65)) (.leaf 128)) (.pair false 0 (.leaf 6) (.leaf 73)) (.pair
    false 0 (.leaf 5) (.leaf 69))) (.pair false 0 (.leaf 11) (.leaf 70))) (.pair false 0 (.pair
    false 0 (.leaf 66) (.leaf 72)) (.tri 2 (.leaf 4) (.leaf 14) (.leaf 13)))) (.tri 4 (.leaf 196)
    (.leaf 206) (.leaf 205)) (.leaf 256))
    (by decide +kernel)

def even_32 : Rule :=
  .even (.tri 5 (.tri 3 (.leaf 64) (.tri 1 (.pair false 0 (.leaf 3) (.leaf 68)) (.tri 0 (.pair false
    0 (.pair false 0 (.leaf 4) (.leaf 65)) (.leaf 128)) (.pair false 0 (.leaf 6) (.leaf 73)) (.pair
    false 0 (.leaf 5) (.leaf 69))) (.pair false 0 (.leaf 11) (.leaf 70))) (.pair false 0 (.pair
    false 0 (.leaf 66) (.leaf 72)) (.quad 2 (.leaf 4) (.leaf 1) (.leaf 5) (.leaf 10)))) (.quad 4
    (.leaf 196) (.leaf 193) (.leaf 197) (.leaf 202)) (.leaf 256))
    (by decide +kernel)

def evenSmall_0 : Rule :=
  .evenSmall (.pair true 0 (.leaf 195) (.pair false 0 (.leaf 3) (.leaf 67)))
    (by decide +kernel)

def evenSmall_1 : Rule :=
  .evenSmall (.tri 1 (.leaf 3) (.pair true 0 (.leaf 131) (.leaf 67)) (.leaf 195))
    (by decide +kernel)

def evenSmall_2 : Rule :=
  .evenSmall (.tri 2 (.leaf 0) (.pair true 1 (.leaf 193) (.pair true 0 (.pair false 0 (.leaf 65)
    (.leaf 128)) (.pair false 0 (.leaf 64) (.leaf 1)))) (.leaf 65))
    (by decide +kernel)

def evenSmall_3 : Rule :=
  .evenSmall (.pair true 2 (.leaf 193) (.tri 1 (.leaf 0) (.pair true 0 (.pair false 0 (.leaf 65)
    (.leaf 128)) (.pair false 0 (.leaf 64) (.leaf 1))) (.leaf 65)))
    (by decide +kernel)

def evenSmall_8 : Rule :=
  .evenSmall (.tri 2 (.pair false 0 (.leaf 64) (.leaf 0)) (.tri 1 (.pair false 0 (.leaf 1) (.leaf
    192)) (.pair true 0 (.leaf 129) (.leaf 65)) (.leaf 194)) (.leaf 193))
    (by decide +kernel)

def evenSmall_9 : Rule :=
  .evenSmall (.tri 2 (.leaf 0) (.pair true 0 (.leaf 194) (.pair false 0 (.pair false 0 (.leaf 1)
    (.leaf 65)) (.leaf 192))) (.pair true 1 (.leaf 193) (.pair false 0 (.pair false 0 (.leaf 2)
    (.leaf 65)) (.leaf 128))))
    (by decide +kernel)

def evenSmall_12 : Rule :=
  .evenSmall (.tri 2 (.pair false 0 (.leaf 0) (.leaf 64)) (.quad 0 (.pair false 0 (.leaf 1) (.leaf
    192)) (.leaf 65) (.leaf 129) (.leaf 194)) (.quad 1 (.leaf 2) (.leaf 66) (.leaf 130) (.leaf
    193)))
    (by decide +kernel)

def evenSmall_13 : Rule :=
  .evenSmall (.tri 3 (.leaf 64) (.pair true 0 (.leaf 194) (.leaf 66)) (.quad 2 (.leaf 3) (.leaf 65)
    (.leaf 131) (.pair true 1 (.leaf 193) (.leaf 192))))
    (by decide +kernel)

def evenSmall_16 : Rule :=
  .evenSmall (.tri 5 (.leaf 0) (.tri 3 (.leaf 64) (.tri 1 (.leaf 65) (.quad 0 (.leaf 2) (.leaf 128)
    (.leaf 194) (.leaf 129)) (.leaf 192)) (.pair true 2 (.leaf 193) (.leaf 2))) (.quad 4 (.leaf 1)
    (.leaf 66) (.leaf 130) (.leaf 256)))
    (by decide +kernel)

def evenSmall_25 : Rule :=
  .evenSmall (.quad 2 (.leaf 64) (.leaf 0) (.quad 0 (.leaf 65) (.leaf 1) (.leaf 129) (.leaf 194))
    (.quad 1 (.leaf 66) (.pair false 0 (.leaf 2) (.leaf 192)) (.leaf 130) (.leaf 193)))
    (by decide +kernel)

def evenSmall_29 : Rule :=
  .evenSmall (.pair true 1 (.tri 0 (.leaf 67) (.leaf 131) (.leaf 195)) (.leaf 3))
    (by decide +kernel)

def evenSmall_35 : Rule :=
  .evenSmall (.pair true 1 (.leaf 193) (.quad 0 (.leaf 3) (.leaf 67) (.leaf 128) (.leaf 256)))
    (by decide +kernel)

def mixed_29 : Rule :=
  .mixed (.tri 4 (.pair false 0 (.leaf 0) (.leaf 1)) (.tri 3 (.pair false 0 (.pair false 0 (.leaf 3)
    (.leaf 112)) (.leaf 113)) (.tri 2 (.pair false 0 (.pair false 0 (.leaf 16) (.leaf 17)) (.leaf
    115)) (.tri 1 (.pair false 0 (.leaf 19) (.leaf 176)) (.tri 0 (.leaf 177) (.leaf 178) (.leaf
    256)) (.leaf 256)) (.leaf 256)) (.leaf 256)) (.leaf 115))
    (by decide +kernel)

def signed_A083_1 : Rule :=
  .signed (.tri 7 (.tri 0 (.leaf 0) (.leaf 1) (.leaf 2)) (.tri 3 (.pair false 0 (.leaf 128) (.leaf
    8)) (.pair true 1 (.leaf 134) (.pair false 0 (.pair false 0 (.leaf 129) (.leaf 9)) (.leaf 72)))
    (.tri 2 (.pair false 0 (.pair false 0 (.leaf 130) (.leaf 132)) (.leaf 10)) (.leaf 133) (.leaf
    74))) (.pair true 6 (.tri 4 (.leaf 136) (.leaf 137) (.leaf 138)) (.tri 5 (.pair false 0 (.leaf
    64) (.leaf 4)) (.pair false 0 (.leaf 65) (.leaf 5)) (.pair false 0 (.leaf 66) (.leaf 6)))))
    (by decide +kernel)

def signed_NC_1 : Rule :=
  .signed (.tri 7 (.leaf 0) (.tri 3 (.pair false 0 (.tri 0 (.pair false 0 (.leaf 2) (.leaf 128))
    (.leaf 129) (.leaf 66)) (.leaf 8)) (.tri 1 (.pair false 0 (.leaf 6) (.leaf 132)) (.leaf 133)
    (.leaf 70)) (.pair true 2 (.leaf 138) (.pair false 0 (.leaf 9) (.leaf 72)))) (.tri 6 (.pair
    false 0 (.leaf 64) (.pair true 4 (.leaf 10) (.pair false 0 (.leaf 1) (.leaf 4)))) (.leaf 69)
    (.tri 5 (.pair false 0 (.leaf 130) (.leaf 136)) (.leaf 134) (.leaf 137))))
    (by decide +kernel)

def signedSmall_PS_0 : Rule :=
  .signedSmall (.tri 2 (.leaf 0) (.tri 0 (.pair false 0 (.leaf 2) (.leaf 128)) (.leaf 129) (.leaf
    66)) (.pair true 1 (.leaf 130) (.pair false 0 (.leaf 1) (.leaf 64))))
    (by decide +kernel)

def signedSmall_ST_0 : Rule :=
  .signedSmall (.tri 2 (.leaf 0) (.tri 0 (.leaf 1) (.leaf 66) (.leaf 129)) (.tri 1 (.pair false 0
    (.leaf 2) (.leaf 64)) (.leaf 65) (.leaf 130)))
    (by decide +kernel)

def signedSmall_ST_1 : Rule :=
  .signedSmall (.tri 2 (.leaf 0) (.tri 0 (.leaf 64) (.leaf 129) (.leaf 66)) (.tri 1 (.pair false 0
    (.leaf 128) (.leaf 1)) (.leaf 65) (.leaf 130)))
    (by decide +kernel)

def slope_2 : Rule :=
  .slope (.tri 0 (.leaf 0) (.tri 1 (.pair false 0 (.pair false 0 (.leaf 1) (.leaf 5)) (.leaf 12))
    (.leaf 16) (.leaf 14)) (.tri 3 (.pair false 0 (.pair false 0 (.leaf 2) (.leaf 5)) (.leaf 8))
    (.leaf 16) (.leaf 13)))
    (by decide +kernel)

def slope_3 : Rule :=
  .slope (.tri 0 (.pair false 0 (.leaf 0) (.leaf 4)) (.quad 0 (.pair false 0 (.leaf 1) (.leaf 12))
    (.leaf 5) (.leaf 9) (.leaf 14)) (.quad 1 (.leaf 2) (.leaf 6) (.leaf 10) (.leaf 13)))
    (by decide +kernel)

def slope_10 : Rule :=
  .slope (.tri 3 (.quad 0 (.leaf 3) (.leaf 7) (.leaf 8) (.leaf 16)) (.leaf 16) (.leaf 13))
    (by decide +kernel)

def slope_100 : Rule :=
  .slope (.tri 0 (.leaf 0) (.quad 1 (.leaf 1) (.tri 2 (.leaf 4) (.leaf 6) (.leaf 5)) (.leaf 9)
    (.leaf 13)) (.quad 2 (.pair false 0 (.leaf 6) (.leaf 2)) (.leaf 12) (.leaf 14) (.leaf 16)))
    (by decide +kernel)

def slope_101 : Rule :=
  .slope (.tri 0 (.leaf 0) (.tri 5 (.quad 1 (.leaf 1) (.tri 2 (.leaf 4) (.leaf 6) (.leaf 5)) (.leaf
    8) (.leaf 16)) (.leaf 13) (.leaf 16)) (.quad 3 (.pair false 0 (.leaf 5) (.leaf 2)) (.leaf 12)
    (.leaf 14) (.leaf 16)))
    (by decide +kernel)

def slope_102 : Rule :=
  .slope (.tri 0 (.tri 3 (.leaf 0) (.tri 2 (.leaf 4) (.leaf 12) (.leaf 8)) (.leaf 16)) (.tri 7
    (.leaf 1) (.tri 6 (.leaf 5) (.leaf 13) (.leaf 9)) (.leaf 16)) (.tri 11 (.leaf 2) (.tri 10 (.leaf
    6) (.leaf 14) (.leaf 10)) (.leaf 16)))
    (by decide +kernel)

def slope_103 : Rule :=
  .slope (.tri 0 (.leaf 0) (.tri 1 (.pair false 0 (.pair false 0 (.leaf 1) (.leaf 12)) (.leaf 5))
    (.leaf 16) (.leaf 14)) (.quad 2 (.leaf 2) (.tri 4 (.leaf 4) (.pair false 0 (.leaf 8) (.leaf 5))
    (.leaf 16)) (.leaf 10) (.leaf 13)))
    (by decide +kernel)

def slope_104 : Rule :=
  .slope (.tri 0 (.leaf 0) (.quad 2 (.leaf 1) (.tri 2 (.leaf 4) (.leaf 12) (.leaf 8)) (.leaf 13)
    (.tri 4 (.leaf 6) (.leaf 10) (.leaf 16))) (.tri 9 (.leaf 2) (.leaf 14) (.tri 8 (.leaf 5) (.leaf
    9) (.leaf 16))))
    (by decide +kernel)

def slope_105 : Rule :=
  .slope (.tri 0 (.tri 3 (.leaf 0) (.tri 2 (.leaf 4) (.leaf 8) (.leaf 16)) (.leaf 16)) (.tri 7
    (.leaf 1) (.tri 6 (.leaf 5) (.leaf 9) (.leaf 16)) (.leaf 16)) (.tri 11 (.leaf 2) (.tri 10 (.leaf
    6) (.leaf 10) (.leaf 16)) (.leaf 16)))
    (by decide +kernel)

def slope_106 : Rule :=
  .slope (.tri 0 (.leaf 0) (.quad 2 (.leaf 1) (.tri 2 (.leaf 4) (.leaf 12) (.leaf 8)) (.leaf 13)
    (.tri 4 (.leaf 6) (.leaf 10) (.leaf 16))) (.quad 3 (.leaf 2) (.leaf 5) (.leaf 9) (.leaf 14)))
    (by decide +kernel)

def slope_107 : Rule :=
  .slope (.tri 0 (.tri 3 (.leaf 0) (.leaf 12) (.tri 2 (.leaf 4) (.leaf 8) (.leaf 16))) (.tri 7
    (.leaf 1) (.leaf 13) (.tri 6 (.leaf 5) (.leaf 9) (.leaf 16))) (.tri 11 (.leaf 2) (.leaf 14)
    (.tri 10 (.leaf 6) (.leaf 10) (.leaf 16))))
    (by decide +kernel)

def slope_108 : Rule :=
  .slope (.tri 0 (.leaf 0) (.quad 1 (.leaf 1) (.leaf 4) (.tri 2 (.leaf 5) (.leaf 9) (.leaf 16))
    (.leaf 13)) (.quad 3 (.leaf 2) (.leaf 4) (.tri 6 (.leaf 6) (.leaf 10) (.leaf 16)) (.leaf 14)))
    (by decide +kernel)

def slope_109 : Rule :=
  .slope (.tri 0 (.leaf 0) (.tri 5 (.pair false 0 (.tri 2 (.leaf 4) (.leaf 8) (.leaf 16)) (.leaf 1))
    (.leaf 13) (.tri 4 (.leaf 6) (.leaf 10) (.leaf 16))) (.quad 4 (.leaf 2) (.leaf 12) (.leaf 14)
    (.tri 8 (.leaf 5) (.leaf 9) (.leaf 16))))
    (by decide +kernel)

def slope_110 : Rule :=
  .slope (.tri 0 (.leaf 0) (.quad 2 (.leaf 1) (.tri 2 (.leaf 4) (.leaf 8) (.leaf 16)) (.tri 4 (.leaf
    5) (.leaf 9) (.leaf 16)) (.leaf 14)) (.tri 9 (.pair false 0 (.leaf 12) (.leaf 2)) (.leaf 13)
    (.tri 8 (.leaf 6) (.leaf 10) (.leaf 16))))
    (by decide +kernel)

def triple_33 : Rule :=
  .triple (.tri 7 (.tri 5 (.leaf 0) (.tri 3 (.pair false 0 (.quad 0 (.leaf 16) (.leaf 4) (.leaf 20)
    (.leaf 40)) (.leaf 67)) (.tri 2 (.pair false 0 (.leaf 13) (.leaf 83)) (.tri 1 (.pair false 0
    (.pair false 0 (.leaf 17) (.leaf 71)) (.leaf 131)) (.pair false 0 (.leaf 25) (.leaf 103)) (.pair
    false 0 (.leaf 21) (.leaf 87))) (.pair false 0 (.leaf 45) (.leaf 91))) (.pair false 0 (.leaf 75)
    (.leaf 99))) (.pair false 0 (.quad 4 (.leaf 83) (.leaf 71) (.leaf 87) (.leaf 107)) (.leaf 62)))
    (.quad 6 (.leaf 211) (.leaf 199) (.leaf 215) (.leaf 235)) (.leaf 256))
    (by decide +kernel)

def triple_34 : Rule :=
  .triple (.tri 9 (.leaf 64) (.tri 7 (.leaf 0) (.tri 5 (.tri 3 (.pair false 0 (.quad 0 (.leaf 16)
    (.leaf 4) (.leaf 20) (.leaf 40)) (.leaf 65)) (.tri 2 (.pair false 0 (.leaf 13) (.leaf 83)) (.tri
    1 (.pair false 0 (.pair false 0 (.leaf 17) (.leaf 71)) (.leaf 131)) (.pair false 0 (.leaf 25)
    (.leaf 103)) (.pair false 0 (.leaf 21) (.leaf 87))) (.pair false 0 (.leaf 45) (.leaf 91)))
    (.pair false 0 (.leaf 75) (.leaf 99))) (.quad 4 (.leaf 211) (.leaf 199) (.leaf 215) (.leaf 235))
    (.leaf 256)) (.pair false 0 (.quad 6 (.leaf 83) (.leaf 71) (.leaf 87) (.leaf 107)) (.leaf 195)))
    (.quad 8 (.leaf 16) (.leaf 4) (.leaf 20) (.leaf 40)))
    (by decide +kernel)

def rules : List Rule :=
  [double_6, double_14, double_15, double_23, double_24, double_25, double_26, double_27,
   double_28, double_30, double_31, even_18, even_20, even_21, even_31, even_32, evenSmall_0,
   evenSmall_1, evenSmall_2, evenSmall_3, evenSmall_8, evenSmall_9, evenSmall_12, evenSmall_13,
   evenSmall_16, evenSmall_25, evenSmall_29, evenSmall_35, mixed_29, signed_A083_1, signed_NC_1,
   signedSmall_PS_0, signedSmall_ST_0, signedSmall_ST_1, slope_2, slope_3, slope_10, slope_100,
   slope_101, slope_102, slope_103, slope_104, slope_105, slope_106, slope_107, slope_108,
   slope_109, slope_110, triple_33, triple_34]

def merges : List (ℕ × Tree) :=
  [(0, (.leaf 0)), (1, (.pair true 0 (.leaf 12) (.pair false 0 (.leaf 1) (.leaf 5)))),
   (1, (.tri 0 (.leaf 5) (.leaf 16) (.leaf 12))),
   (2, (.tri 0 (.pair false 0 (.leaf 2) (.leaf 10)) (.leaf 7) (.leaf 11))),
   (3, (.tri 0 (.leaf 15) (.leaf 16) (.leaf 12))),
   (2, (.tri 0 (.leaf 10) (.pair true 1 (.leaf 11) (.leaf 2)) (.leaf 17))),
   (1, (.quad 0 (.leaf 5) (.leaf 1) (.leaf 6) (.leaf 12)))]

end Shannon.Adm.Partition.Certificate
