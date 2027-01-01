module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA18
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA18

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A19 -/

namespace PartA19

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁵` with 3,801 instructions. -/
def planB16 : Layout :=
  ⟨31, 0x7fffffff000010000649000000000000, false, layoutsB[16]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1146 1 (eval% numbers 1460 "
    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")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB16 orders0)
    (eval% Pages.write (rows samples planB16 orders0)) (by decide +kernel)

/-- `bin² × shell × tri × bin × shell × bin¹⁴` with 1,572 instructions. -/
def planB40 : Layout :=
  ⟨20, 0xfffff0000000000000000000182c0, false, layoutsB[40]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 501 2 (eval% numbers 1132 "
    BGBc3U5NdFmkcdx5wfQ4yxtDCtA9GppxoJBgfrw311L+8xL82C/fehZNh0vebCMsPALltwwNBshm8SqfmJBaO0IBE4Iec9
    h8JAAL0L1T5Rkw9JbON/t87Nas/RRF5rC/qIM64T+YjxdS6Cfa4R7YrOQmB27J9ixoZFSslFT/VnS8PGyWEIkkf8lB0PcW
    ceGn6sVnbOx8gOMaLf3FG+7+7Lu0QgViYB3PYP0d0yxLL1rON1Eglffes6WwfTzBsS3Ti8AG10FYcr+PVxW2Pq7SzYPW7b
    Ff+k7lxGJkPPeEJLkhK8yBt9DX827GF6quES13oanHSHudHRebUsKgyjBmVeEX987pbZ/7hTL1ERCqf69U6+j7sVQ4TPvj
    AhKRNd1GxoLhPAIfjCbx30a2x7rUp5Jg5pphRuj0aJqXYU00OJOPFW/XSIuNAFTgzPJLvDR0kgcQtNQU1F4ZC/4Fw6uand
    w/vIb0TAmtW78E1Y2NQhksA22aiOvuk8+jps0LLiRR0k5BJqGeWh1KluMRKATs4CxnXGids5owXcK85cGyIXe15SjFDITh
    TEm3a1aaNfO+5ZZ9ul4juQvhYxynqEVANxRSefD+k7ayA9QFOPsZAiSNbp+fSBFEHY3zpq9w+6MwsRyuVY92T5UhFhAtJ7
    wy1/0W4L67C86IyuDZQUcN2eJzs9YB0WYC10MqCG7FOUg12fYJm4K2x0diy1H0yHnZPrxfaspndksJe154l5BLbkXgcmts
    JRKS2/D7CZzy6dxp6RCJ2WbzHW4g9BCTBM2cr4ZSznUM9OWotsJu3rEKCmKUD5fsjzj7HeSLo/nla0oOc28oawQEPVt/7Q
    zslUmQljW3j/sSHa1O4+7NHdDvGTESv+Kl9MKbsW/EeK5+qXHxI5CKRHLryVp2sDjDPrCkr2S/uqGM4k6Ke98roeb0u/Uu
    jhF1oeOFqn9DldDgenbWoAwsNkjIkH1M6BowqvMa3o4WyY54cUBOXHwGezTn4N7Ig84FCwrRzPdDqIFkzpMgDpc+LBTxKp
    FAGpTlINwhPxYCcdSscyYVy6ZndGL6+bvLMVTAKvxyyO5tPKpyT0EjDkkJLFFagkkEQC2zIlvKaN5uR6i9nKeqc/pEropy
    gi24wCvH1Y4X+hzSkhQtU+bGHrsCP2w80fiWPT2uGn5mlzGaclUbmRzFOnzsNkN2a7VmfWAaRF4zbI+/2y2PgiW080GLUV
    LFiyDPkleIhVyIuDaJaryAE1wEu2ho1SN/cnDmH16xFBlQfxP1l3xbmUIdO/Fwb2h7L+cxs75uLsQ6qBjX/VXFijYKkf3z
    Ph8AtuAEGkwz2xiG9zpP5/L1YLvRLPGwOc3SItdOK/LE3FriKHAZqBI4c+UEzNvGvlLBc9ZM42kcyyyPoQHEn1mTfLhHQI
    IfeGjh/LOtJaXPVrfD+4T4MsRXY/XY4aFLPnnyf4OaMqj9/Zzyqgswv1ulT5NU2XbAglOYr2e8QRbfa/IicONCZeadjKkL
    y56CzqE+ryfMZ6Ui4YQIMazYdexfrrsMkDK9MDEJbTKq9qkkWId8V/6sPRmGF6CyC+pWTEON8Sb9xV529MtFK2D1WX7Iz7
    wx9IuFzA+EqEf6pDByyoxu68esNB/Zu7MtgjXsVI03XnaLxH9582sHy50wrP5V68GHwYmDbA8hgCywkxP5l3f5VA6woJoc
    qgALwUCWGBbMzUwXvvhalkC")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB40 orders1)
    (eval% Pages.write (rows samples planB40 orders1)) (by decide +kernel)

/-- `corner × bin²` with 21 instructions. -/
def planA71 : Layout :=
  ⟨3, 0x7000000000000000000000002, false, layoutsA[71]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 6 1 (eval% numbers 26 "
    AGFf4PUCm6J5qQGMF6/WDdOPHHyZIgARKhHpysuLkN3S5")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA71 orders2)
    (eval% Pages.write (rows samples planA71 orders2)) (by decide +kernel)

/-- `trit` with 5 instructions. -/
def planA32 : Layout :=
  ⟨1, 0x1000000000000000000000005, false, layoutsA[32]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 1 1 (eval% numbers 12 "
    AmBI3MSPU38wmIJ8PH2a2")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA32 orders3)
    (eval% Pages.write (rows samples planA32 orders3)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA18.total.add sum0).add (sum1.add (sum2.add sum3)))

end PartA19
end Shannon.Flower.Wide.Certificate
