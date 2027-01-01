module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA24
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA24

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A25 -/

namespace PartA25

/-- `shell × tri × bin¹⁷` with 557 instructions. -/
def planB5 : Layout :=
  ⟨19, 0x7ffff00000000000000000000000b, false, layoutsB[5]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 175 1 (eval% numbers 391 "
    IAfPjoyuJDI4O3K9VnCSUsWP3yuHJRUP2aBA1b+lszPDHWOEt2JQkXfDpnp5xw0+ZHlX1ECObTEqk0wQP+ASWZGIpdWBBB
    PasZv/iAQz9UkIRr+Dlr9MxJG6fqfL1deGdmZXNrgT0gmm6QNHAK1Uxozg4GiiC9R0W1NoR8eFyvbUR0V7rABmwHA6dd3W
    UH39eK/Scq0cvN/OORj3W/eNRQnziuAO1byxbzigvJeayHCRMQclQAZSb+HlBNTzlrmHG/XADGVOSTOOJACKznpUlZdNc2
    zzwus/VQNEwZLAm+ox2Rvrmif8FGDBHFdCwGnsmmo/MPSOFDIGTTpEpCbFFWGt3puQDUBSfOzsYS6a7HMU9p09HT0034Ad
    8hxG7gsni9Doo/uMuMRYPCzAFnj0MVlMGTjXGcLRvLKenrV8HdloJoe2pMTonNQqbAhSLtp3eG0nSFu+qpSO9BY")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB5 orders0)
    (eval% Pages.write (rows samples planB5 orders0)) (by decide +kernel)

/-- `tri × bin¹¹ × corner` with 513 instructions. -/
def planA33 : Layout :=
  ⟨13, 0x1ff000000000000002000000001, false, layoutsA[33]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 116 1 (eval% numbers 170 "
    CoVcrTJSztx7vwdG2C973OGY8qtJgqElA/PJ4rlE6A0+OGY7Nht5CYjKhlFXUPvqMRAbZASniXjwLAgdbKU2y6W26kSkvN
    J/ZP/AIsNEJBiAXjEI7Exp7HPhouo7ybKBqVMpuJTfI3nMndubbo+3Id2tXMQsO/FIiU4TxORxgIAL+/PW+a4dnjAfgbh0
    fmC0N66TqQj2YKEZ6BUeHS7wmN2UvUp6AYKOySTnj")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA33 orders1)
    (eval% Pages.write (rows samples planA33 orders1)) (by decide +kernel)

/-- `tri × bin¹¹ × corner` with 513 instructions. -/
def planA28 : Layout :=
  ⟨13, 0x1ff000000000000002000000001, false, layoutsA[28]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 116 1 (eval% numbers 173 "
    AC9fRGs1f/5Ii2u6WclC+zE1PitfSgBFBOqP93eADQBU56RrVhvrPERxMI3GDNinvnBRAa4yg5p4GVFOhue01segITWfPB
    SayDOGn2FkgKbawQ0BknfiViXFRZptw2SR+QLeaQzuaRzl8J8bbNbOXZUsAkuz+LyOTyILKhrjqAAA6HJG/y2hYYinU0J+
    TH+3z6fq1nfG3BCmkME3IXVlV2Vm2oREmsbYXhX")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA28 orders2)
    (eval% Pages.write (rows samples planA28 orders2)) (by decide +kernel)

/-- `tri × bin¹¹ × corner` with 484 instructions. -/
def planA70 : Layout :=
  ⟨13, 0x1fff000000000000002000000001, false, layoutsA[70]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 116 1 (eval% numbers 163 "
    AD1PRLbDQBOAM3dSwWmlI49XiysmGXA3u4uSjiQTCKjB+0/iEyrAFifzwIzvXTwnfc8DFSB5BiS7+4toAJ/+ilBID9Mr9w
    CjBMBmZka5WSpSlIxqbC/Aoeyp6DrZ3fOvDkgKCGVGNkNeFy0m5waZ6jDqGRops3d875xU+0AAAcaalXdoVDb11ZdY0KjA
    wFg98u43c+4RcvgCbcWWywVL7/jHzFauPOtWI")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA70 orders3)
    (eval% Pages.write (rows samples planA70 orders3)) (by decide +kernel)

/-- `bin¹¹ × tri` with 442 instructions. -/
def planA12 : Layout :=
  ⟨12, 0x7f8000000000000000200000000, true, layoutsA[12]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 67 1 (eval% numbers 110 "
    ABzbCCgtFQfH6UdUMMAOvabgUQUOdBEOWKhQ8+Y5JW1I2U0D6OCDnoYKBsZcr/JpQ9Hy7hFIMWkK9C9Y++mwv8pHJyEP7y
    aKo3DPzYb1VsXWQxuVXBxTi4wO6TeAXD83KTXBINsyhktE9OCVn")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA12 orders4)
    (eval% Pages.write (rows samples planA12 orders4)) (by decide +kernel)

/-- `tri × bin¹¹ × corner` with 326 instructions. -/
def planA62 : Layout :=
  ⟨13, 0x1fff000000000000002000000001, false, layoutsA[62]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 73 1 (eval% numbers 170 "
    AWVeEEVIzM1hJ1OwQEzZ1VSw0vRdX0nlyvmWMUproFqJYs4uxorObJRlI1j83oSs/jrtMCeYmK2vnoAAP4wE+PEQZzBKNe
    E8O3rE1r5QrZeB6HQE8EX/tsvezXazqGwjrMzPTHAsVdUR2FA8u4KIxN47xS44RPPNC4t5/rM/XdL2qJtHYvGmMGFYHKlI
    JoiD78SadVQnVB7PgX3FTOtvj9h/N")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA62 orders5)
    (eval% Pages.write (rows samples planA62 orders5)) (by decide +kernel)

/-- `tri × shell² × bin¹⁰ × corner` with 302 instructions. -/
def planA68 : Layout :=
  ⟨14, 0x3fff0000000000000100000000d9, false, layoutsA[68]!, by decide +kernel⟩

def orders6 : List Row :=
  readRows 82 1 (eval% numbers 214 "
    ADnIBMcFIE0dyhYABLShxJCxBxbTCxKWrXHgqL9NxEqnh6dAnHf6+4In0LRyhkMQeBa9SoMi+tbOm8RtNLjNRmnD1FkwAa
    H8xbU8KNVQBHy5rvRDSKHOvt2BYiyK+fCL4D/63bU629vPnhIuJcqUiuvBRsO+r302+5XhAG+RBem+W/tf+1ZNolG3Zar6
    K++bTnUMLEdobhk80kymyDpikbtQQAz3L+oYya7PAaynpAYCzBUpSbVonCcvG68+Q6GYfcs")

def sum6 : Subtotal samples :=
  subtotal (rows_ok samples planA68 orders6)
    (eval% Pages.write (rows samples planA68 orders6)) (by decide +kernel)

/-- `tri × bin¹¹ × corner` with 286 instructions. -/
def planA67 : Layout :=
  ⟨13, 0x1fff000000000000002000000001, false, layoutsA[67]!, by decide +kernel⟩

def orders7 : List Row :=
  readRows 62 1 (eval% numbers 162 "
    AGVHoh9DzWjulvu7vtwMKdqQs7+boCMlld/VJMCPiMiwgIRBBgucbuEdXASXKxPdCDNc5ZrWF0AJD/tqRx5XxC2tbjzq2T
    yLe61vRM1QPJ+BvdwkGZ0+CK7AEGG7hMDlecURioSUKUl7ue1JemwogqI91coi72a8S8syj8QzodRPeK3nVPb3+MN5M8GQ
    wtdkVYPjy")

def sum7 : Subtotal samples :=
  subtotal (rows_ok samples planA67 orders7)
    (eval% Pages.write (rows samples planA67 orders7)) (by decide +kernel)

def total : Subtotal samples :=
  (((PartA24.total.add sum0).add (sum1.add sum2)).add
    ((sum3.add sum4).add (sum5.add (sum6.add sum7))))

end PartA25
end Shannon.Flower.Wide.Certificate
