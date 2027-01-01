module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA12
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA12

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A13 -/

namespace PartA13

/-- `bin × tri × shell × bin × tri × bin¹⁵ × corner × bin⁴` with 985 instructions. -/
def planB24 : Layout :=
  ⟨25, 0x1ffffff0000000020000000000010c8, false, layoutsB[24]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 307 1 (eval% numbers 573 "
    AkJBglo4nKDmPtz1gAxB2ilk4RCjUu48gp06dqGu6smQBu8fAFfvcRhCMzr1TYi2YVjQX2hZ7eEsaWgRNp6FqLbONTIaQ9
    F6jfnurHW8uVH8z46YAPrVTio2JhAD8VPaLyaavZGFJwzt29oZ1Ra204yboWWLE27VWfpixmUSsq8Jt1mKDqe8Rdf5TPPT
    3I4xrhLMr9pWC/7zWD1s6ugf3yxOabJ3Ivajr4eYL3NYG+eFW7TQL1QUhZ7YHflSJ8kFqV9TXNNYob3sPvq/0cLHS6w56m
    rFgK123KA8a76X2C0yOTMkfCzPV9VnE8nRotjCFuq1X9SaRkgX/6vPdzwbkQF7j320ikyZ5sF2xhbVs2/UBe6TNq0KARJP
    1MvyxC+dqPiAd6jMGjabD+rSCscmeSSifcXZT6tsJ7yr8/pL53WBewAaqkcIfpV9BGz1+dts8qhlF+feguuG3fiXJX1I7H
    4aNP6EsF/K7z3w8F68OY2W9xbTXLV3tw6lQ/VNWnt9Vc7YyEO2+Pb6K9pmO2XAO+tD4390aJc2/wP5nep4fPqGeulTRxAk
    hNeJXNrHVTthxfqTu00nZujR+jtV1moh/9ulAcMNrW7lWwxz1eP+nqm2+U54UXbLRV7nCtolhltx0MEF8u1BySaRX3Kjox
    bqAqf0EViy58LtClii/rg26UGLIzu/7lANH+80ve8WKmTsbNoBJNK9f+F")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB24 orders0)
    (eval% Pages.write (rows samples planB24 orders0)) (by decide +kernel)

/-- `shell × bin × shell × bin² × shell × bin¹²` with 967 instructions. -/
def planA40 : Layout :=
  ⟨18, 0xfff0000000000000000000180c3, false, layoutsA[40]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 223 1 (eval% numbers 542 "
    AARQOu4a058UVhDgXihq3DHZZUEK6Dy0PfrY09WJx2rtv2py+BZ7vkT59nl28JN/EBO8FNnaBK2hT6hBiD6B1J8SibyM8t
    RSyDkZB8bC19gyHBvBWyDS9dcExB3To5sQRHJ20rq18a0tHATWeT8ahw/oei1c1Eu2u588oCEjk5J9JSSuzuhbx/ZlPWWv
    EshY0cpiL/Sg8SiphrQVbj0yV4ZkBAMvApJAcHlWgDuWlOzG69FOQOs7qPAGAElqsjtK8i0qi+zYchkzb+fjbvxVbG9qbM
    trppk4Ebun6SdBEdpY73q5RkxDE0hR0TqO6aK4NReHV27Xc0sSusb5psBCoWPwp2MWzEQu76cG8Ii/XqlK1dn4NjeeZfHk
    d8i9uCWpJ+ZWbD9YWWwF2nSD+3Ur4JbAntRgJM/yDPN9IoxHNHpAZbm/VFGx1ELESXsZSeoaZLbjgiSIlWwki6kSBLBPXM
    2PMryc9yFfQ368P8+EfHdj6md8TGS2t6bCGRC/HPekaKVZduO4NKIiYS5YmCQ724SSxBpHW50d7Qo7xW5SvGslFjCUw2Mx
    4Wo65FkCgkiorxjHxOy7FbQber09MOWq6dfeuuQJhgjgpkx3br8QRoM")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA40 orders1)
    (eval% Pages.write (rows samples planA40 orders1)) (by decide +kernel)

/-- `shell × bin × shell × bin² × shell × bin¹²` with 967 instructions. -/
def planA49 : Layout :=
  ⟨18, 0xfff0000000000000000000180c3, false, layoutsA[49]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 223 1 (eval% numbers 529 "
    AAVOPF0NAQLO7DX7Rx3Ql5d5LFNNrrpNKFqJUnZcWwrf4t0k/EibJZFFORMXLcw2WZzDCyDzkMVUdkJdUUp5O7eFV/hFkF
    Ae2KXnZaov/6nbprQOfuIIwYAZXRGZMkPkAXhwB8cDQf9sCxlZjY3KYvv3Gl8HMd+wKr6QZmLo+IeWZuHWmSBxJbji4Adm
    u8K33RrOnIKOydtT/DhhevpyXTp1E0O3OBEy7v9vMuOXJMSbkFXBD3HCq2lZP37tN6falVWS+01z+dGYLHdByCEhzVXxOT
    ITc4pZRf5SvUyt8IpS+BxWNxMqQUGo/kaOEpj2uP8RiBROAJqSLyMjjgYkRN3DTfNQaOeBf2iyUtvm3SLQQL7dLUt4LCJ0
    6FfONZCiHcPPRMqUFsw7ApFJDFuT3bGn4j0vREdO+/lzBz8m3uxg8etuuI83c49BoQwIZ8I1DKgphM450qVRwun3a0qcKb
    dE8TjDISADt5MzsjUVG0Iuf4CIqeofG3iLztoFo9ueTlEWA5BANy0udCR3Q4xu5/JHROjSb9YukTx8i2k4TWvv5kCV3kYI
    PV66/aYAqmd6fdSc/3k/DuvkuiJ5+y7qADfJlNlmJOxJnErLJhXH8W5ai4x3O")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA49 orders2)
    (eval% Pages.write (rows samples planA49 orders2)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 895 instructions. -/
def planA17 : Layout :=
  ⟨14, 0xff8000000000000029000000000, true, layoutsA[17]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 129 1 (eval% numbers 148 "
    BwWctesAcI1ee83zqc5gAfoMZ1q2vYCJrMq9KnR1qokWoWddAGk+RbGU7R+8mefXT2jBnN3wwmJIgI7Hhq9FQrbMCeQaDA
    oXMd7C7uRmzzNMI61HbyUZf70skkmXm+Voounmqb9tKWhZZnkZB3D7WUswXAFZgERyd702NXF9B4Vw3jE3HU274l5u31yW
    Cd1Tm+SSefIZ/XY4Adf")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA17 orders3)
    (eval% Pages.write (rows samples planA17 orders3)) (by decide +kernel)

/-- `bin¹¹ × tri` with 442 instructions. -/
def planA8 : Layout :=
  ⟨12, 0x7f8000000000000000200000000, true, layoutsA[8]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 67 4 (eval% numbers 278 "
    ABbTiPqd/qCHRDLTvAAU/48Uq8qVGPx+Eyy9O4CBPHKuXsjxVzFAZLnLqNZOCSSuEPbNl3AaAA4ltDRBOXZH94fHcRYL1A
    2cUF8/1d2tiKwW1o/gf+0bJft70SBJ6CyM3amtVL3UaVIYp8INoHtPxgwnPIn0JGN4Q4A7yt5t81TBzDOi6Lv45zXhg+d+
    WWG5Oq7vDgLVX43Xz69fJ3AgJ2GV7R6Up69XZUVVq9yapfeXoPeSTsJe3udgqfrnlYePB1yOkAJ2TJgoTqTJiJM40++anA
    ZvLjqHQW2jS4zpUX3MU/2hO/y4Zq5q/WsIbUJhtTp5dMk3+Fn1K9YJRTuKbRXJrE2KQinucFGrIgMG0pNGQeMk8/FbuPrv
    j1OlqEdMtO3ylbTHA8VWarCfWgH+o5tzpcm")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA8 orders4)
    (eval% Pages.write (rows samples planA8 orders4)) (by decide +kernel)

/-- `shell × tri² × bin¹⁰` with 832 instructions. -/
def planA45 : Layout :=
  ⟨13, 0x7f00000000000000000000004b, false, layoutsA[45]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 159 1 (eval% numbers 191 "
    ACNWBEDE6KJ4fRIi1cQXa8nsF6WStkuy/+U35rzakI1Lh2WYog9dOlFMeA80Lzeye9GpoJgnd8J2eNwHtWQd2C9BrzfxxG
    0UFo0zD5X8vybvnvlO1Zqg5pjAPMB/6JbLwzGVSJvzltlbsIWrwUDBuNm0OrxYi0bqoyixKXCcQfjFLmkq0kjwU/FMfUet
    LgtaBmzp0YDw9Ud6YZWfAPYieSI8o+ZwbOl+0T/IWKXeEzQTqcWth5kVeByYEuQkRBynKYH/4FW5FpkSAQ/t0N5KcQlbx2
    VGQ")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA45 orders5)
    (eval% Pages.write (rows samples planA45 orders5)) (by decide +kernel)

/-- `bin¹⁰` with 237 instructions. -/
def planA59 : Layout :=
  ⟨10, 0x3ff000000000000000000000000, false, layoutsA[59]!, by decide +kernel⟩

def orders6 : List Row :=
  readRows 28 2 (eval% numbers 160 "
    CIQUH7zUpGVWqw1Xj18LYxIO3Bhx69gkEK2FgNnUVg+GsUuCHYb5CVDjqe3la+QVgRtdTuZZD6PrNjISaFwLGW7uj5hQRD
    0uVG3DG5K8S8Fjs+KebTonyqZuaa78VeXL9XUqMsr5Qoa31ls7tdF58jHRGz9lhFmimzgpfHkx8egalFCWEy+VwYMQp4jy
    pDYvj/k1LGTomBSP/cW")

def sum6 : Subtotal samples :=
  subtotal (rows_ok samples planA59 orders6)
    (eval% Pages.write (rows samples planA59 orders6)) (by decide +kernel)

def total : Subtotal samples :=
  (((PartA12.total.add sum0).add (sum1.add sum2)).add ((sum3.add sum4).add (sum5.add sum6)))

end PartA13
end Shannon.Flower.Wide.Certificate
