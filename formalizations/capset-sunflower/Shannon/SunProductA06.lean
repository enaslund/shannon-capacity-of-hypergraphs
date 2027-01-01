module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA05
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA05

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A06 -/

namespace PartA06

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁵` with 3,801 instructions. -/
def planB9 : Layout :=
  ⟨31, 0x7fffffff000010000649000000000000, false, layoutsB[9]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1146 1 (eval% numbers 1457 "
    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")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB9 orders0)
    (eval% Pages.write (rows samples planB9 orders0)) (by decide +kernel)

def orders1 : List Row :=
  readRows 1146 1 (eval% numbers 1407 "
    GqSPkw6FLEp5F8w8XbGDc6QDoA8bna/vKfdMoIayffrOLJ4iFpfGdd5hrgC7kY065UTHg/2bx2we8+Ro/bKMyvzTQ989LG
    y/GmXholjS+KgOHc0j4kDN/6udWMB25CjAAZkWey0Op+bvHaby0zG1K9v6yvfYCnc/M18wdOezrznAoEDvGqEsoesCMPJ4
    DB9nEHWRZl8JLdtBMDvWmCj6OMj2CC3mLqsFBd52MjZ/tQY9IqUCIhv6yLmKkKiY4oR4922eN473MJNhVVWbJ6Ifnd/z7Z
    jGuqeHtQoCN0vj2cvZ61khFPsKlMIDzuLKL2279IyHS0+xyAacMDvD+7ZWtckE6brl2xLCyy7I4fz8Pwxp29mTw+JFzkKK
    IuPZLxxKh2S30pMIg7YrXBX4SJDKHHOj1e/rz/K3mi7UN7Julbn+jslkSN2egMna1SzEwCt7m+q0TNu862axj/1GVUQMhh
    B2VlboQRezznqwPpglMenKPm4yWWrTNUEVMAb7ILs/qqqHsnx1j3eZSTFsqGd6AeMO4yWwHbMrO/sfH9U3C968WoSVbuln
    sWMp13FAXzySFdMNaY1SeKBQFvhW4j/Z59b7gEjb8aqOorKzIZzuwiWmaptmswY1oab7ksQP8QCswCiBRW+zviZmX7kdsc
    EV+9UdqxwqR7bw7BPwSgzPB+3fBy+m/zzqQgwWndO7pZsla9PASy7MHegc19+SiMmysQKQ+vI6kz7rra5vctjtCz1BfcvC
    C9mVdDiG/Me0mF47C44XDmPMDHhAub30gKmnV/zaSKgdrHq1s3ly4wxULPbf5R47JWcLwI8OwNx+GStkTj4fgVFBCnWP9s
    WbmhHhIZQ8SqHEZu0tCtzxc/CghueYHhGT7X5rq1BeIzhiOr40tSKvZ5PuaEP9XC3lvVsZ92KZqi3fLpUnWlYrhvDeVSQa
    mp2/FpDv+7pvlMHxbqKNY/OoqlG7vIDwZAHTvRkDraHTM63NZWMWE6zQ+ZLEKNtnHmTWiA7mYdNwxv3E2g+5HF4RPkMZOC
    JOysK6hyijo2+hvxq2zRzfvYD1Khp3Yf+DQy72eYIPhBYC8ASVOiJroNZtVRnt7/F3ICV2g7bTY7XWLk6aUbViKIIpiMgI
    4XYU/3d7cd0UIQyeSxczcHYqeSJeAA5sYCCh2lJAfPyndamqSItgOG2xk9yRnrslEljKJiaY5WDTyXQk4TO3x2e5FFO+W5
    Sjr6VkXj4kKiMj4hkdOr5GMDN3zEpvuvySIzSIV0Ip9KKLXfgv4+rO3KHtVWYyxMzhWW9MOV1W/hH1MzXZlIB7zM3p//dM
    cQMAROq0Aw3gTfFjAGCVTjtRimIudzrP+iXkj/cWvctTXTtpLKTlkgFNK73+LnHdqTBkKnALlL7QhUPkCBWysvb76V+8lC
    yOT829vfXzjICLXKXk9/ov71ceSHPsfxckpfa1l32pppaJO4IcLRjzZIBsN0W0Xs+zsPsKKlPNDJ/PR4kDjb61HsH4Qrd1
    SsR9sjSyCxpEFD+0yntivshZSUAaJIELqRaphuMCLMqJHsTDBbx8KlxuREFaUMV8A/QxWp6rMwgzJcb9+PDi/PZgq7JKs6
    6RDRzSYDzrWa4LZuiwsx6NbgWNX6vaim7spANwSt0EDfcQXVRklgAyjvsoyRwJt61I1LniY+5+QmKM+CuAEdyn+UITYHQI
    kcbIShdRhYBS+TAmrVwUCNTh3GZ/YHAUES6jE119OXkg5ksciiO02HQBAR1/XdfN9TubWvRGYAzqFr+V+YU6SknI4101go
    HfJ+PX+ixLPvSxW/fRTVfzYCx+Ok3UthiyM5TzamSoND8kT+vyu1vLDPnuqHzDac2auGb6aARWMFY5tzmS3aol4QPofx5+
    SPyNxQAHfC/GfMpTMDEk+63nBbckxEGGwBup4zgU9pdgYoDIee1Na8jL9S8syWH1Jmc9Xi13bwDSx60vGRby5Z52txmg0W
    D1F1PW8g3672RcbNT1FuEWa+2xdH4DByYSXzm8Klyw0yjawEFGhyVKCx770xvacqoJziZ2gtjfC0xcSBL20Xj5YSD8S/S1
    iwX7OtQMoFCHY3Drj+aMz98hNQxi1nMvC1fD0FM27wOSKwzjay/NZwZjYydaJBF6pN44c648nLVifGaMH+3nCZeOwWWzyi
    LxVx469SxzS07wg2HFnXNnlkCj6O+yFW76q5Cmr8srsYCT8eL8S")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB9 orders1)
    (eval% Pages.write (rows samples planB9 orders1)) (by decide +kernel)

def orders2 : List Row :=
  readRows 1146 1 (eval% numbers 1439 "
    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
    R9ut+")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planB9 orders2)
    (eval% Pages.write (rows samples planB9 orders2)) (by decide +kernel)

/-- `shell × tri² × bin¹⁹` with 1,075 instructions. -/
def planA25 : Layout :=
  ⟨22, 0x3fffff00000000000000000000004b, false, layoutsA[25]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 338 1 (eval% numbers 553 "
    AAVJCeqLByZhul+aLGyI++6oU/xyvurMNfadbs5Ro0/vemDVVpLd+v/1H3bPhlrqsfOxiNVT5PtcUfbuLoCkGyaJLNpLPf
    ASh43gHeQ5IDCOf6CWTQdnmBl6HzdVZtNuIrqGhQP5sF0Xk3mLq2lx4unAu+cforsk3LlFZgoq7Us1diAFOgRZSHkAFOVG
    i53KhaDC5cwxn4WMlb2/4jUmmAia9Q27mnxyPTrNlej3U+U8pGubfT9BFWAu7CxPMiVkrLB9ab3SDw51TFhoEIp32CbZAW
    IHa1/Lf7fqc9d7s691V96atlm+nGJaVlA5cAmzfqsqd+3PAgOs8nu+74nBRoPJxSNnlt5RcQ/vpwjpTlI5V1Gl4LlYYWO/
    ISzWlE7adKbNR/GdtwgVJ8qxv8bH6vrQi9CfpVZbVpfbCNJTVd4EiCIdn+SigKRPjlG8GWo8I+3BYVdgZAYjeUFJYIbB9g
    IskWJY1XiAuLvLtygoeCcfYTEEbXLI1YwshkefwHTWMyxFj26AhU8PcB+HAU+lvxDrWYgBFyeq7IpNL1l0EYGHj/HpyW9Y
    EP60Z4PyK65Ksyz+BG4zKmgYJla0rZOvmFRsze9MOCoN24h/KRJfFUs/HF5nAnsLiSaVpIGfSeHwibYEqIySaHOu6c1/s9
    dtq3CO500G6f9qkj1T684jkkeXVH0QhDxBY1x8La9p5uLxxbNaiCPC7jH")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA25 orders3)
    (eval% Pages.write (rows samples planA25 orders3)) (by decide +kernel)

/-- `shell² × bin⁹` with 217 instructions. -/
def planB34 : Layout :=
  ⟨11, 0x7ff00000000000000000000001b, false, layoutsB[34]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 56 1 (eval% numbers 147 "
    ABKMCdrMyZPLBwtsgVYE1y2e+/CYP8781LTULnn8by5tEwJIIyFOlXBBDBMQAHPSycB34iyOQbq8oMKFGuRKCEbHSGDB63
    tR3nNJVbBKS+3h4Cjlyq1QKBsToH05Qrl4RIblDYVM6GxlgjHKdp9pLQbWRJz+ZXyW6n9gbvpo+NaiUZ2w3XjhnjVw/my0
    7qp")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planB34 orders4)
    (eval% Pages.write (rows samples planB34 orders4)) (by decide +kernel)

/-- `corner` with 5 instructions. -/
def planA46 : Layout :=
  ⟨1, 0x1000000000000000000000002, false, layoutsA[46]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 1 1 (eval% numbers 14 "
    AByCAcyoijUWekqXmoDiHEw")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA46 orders5)
    (eval% Pages.write (rows samples planA46 orders5)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA05.total.add (sum0.add sum1)).add ((sum2.add sum3).add (sum4.add sum5)))

end PartA06
end Shannon.Flower.Wide.Certificate
