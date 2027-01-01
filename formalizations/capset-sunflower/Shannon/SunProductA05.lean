module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA04
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA04

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A05 -/

namespace PartA05

/-- `bin¹⁶ × tri³ × shell × bin⁹` with 2,474 instructions. -/
def planA48 : Layout :=
  ⟨29, 0xfffff000000000649000000000000, false, layoutsA[48]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 732 1 (eval% numbers 1090 "
    AAlajqLITNlrAKETuE9CcM7SqkOl/HAqKg9ZH4c6je6lN7VBFrrM6c+brUhwPfetYVPGYwTtICMMggWTk5J/z4bBK4xvIq
    jwnk9YhHMrWvE964CCDMnpC5sJYMJe3bMdDgwZ+Ld/7GqdkWFFkhYkWiDlh5GA+LRDTLVphRk67qpbVXsfKuuKS+zYTqab
    Ve5VK/z5HOvIximz+Oucupa+E7U97Y4GFdEMDab7CI48MZeHhwFP+XMztEelVaa3D3NEoe/LtWbS8CmECOt6yiUg/kvPFd
    gpFwc/DiyGip3gj0F2YIFpKFPUxNhoqNy8mNn0nGiwOoo/2Dyk/Ezbyni9ufL4K4F1hXlmhhnDotPLLQRKnsUCKhM3uEn0
    tluViL4N7MkqJewbOGNe15cvIvCIFZC/YU+0+DWflsXJZGuC3hrzZiT/NCK3oSA8lvmy7KvEXdSVhrw48IZI29GQnzAETF
    XK06UhjbU3u7dIlhER813laALpYLLKRUlha3K/6SpAh8DjHZ9jnMq3EtW1xvpkxSciIKM8adXvS4YjYX0CxGTL1kAF1T14
    WKV3Y07WFPTd6T2uyxYeCKL75kw70izY8NIOB+h+FqBSSLR2jZYBOUs/IU6/1nTcH7Bvq4Mr5gJKP5YtIFMA5LcIY/7iG1
    v6Dm2HzyErsznLLXXfDXAQ6qK0py0ohtllNOpPGnFrSDMVouLceeVYqiPgznI5Z0S9oczJnqZjxEPx0Yftn51UtOt9KyG1
    LA/LkqQgipj31B2TaThU8CqlFou2laMXh6SiyqYwg7+alabg0sd+TwUtNHeGtUSE4c2FGb9vhARYFq9LoeO0Xc55RHDyM0
    Mqcsr+kmXnaNjiVB3WRv+FNeZyOpc1hoYEWFW7X772hsPNqHFmui9QTUHiUvBx1K+73DY4b6SCWlLNRujraJ5QFfZIYowe
    ppzfGYLN0437EcqPiTZWIE+JKEh6Ie+0PAGmVcA4ZGZGTy9Ax7VNeONtr7CMrZHE1SgZH9789Qx/XQevofAvzn3Czv+CoC
    UNYfgcc12PJ9JRkMWFkJXIWyIuniEIlEugs74OSPtB4xfO1LkmFv15cxVHtWxNpm6mw1JPiy2oIE6vGpuGP66yTtxfLOZ4
    e6vE9veQigGDN+w/A5kc+PpFjFzFztpMqLEEO03i31u3oFvhv3O9k+irn+4H5pUH5KR+7N4MFJJ6Lzx24Z2HXbkp9ZZ0Kp
    KGeF6ks2yObfBtZ20jw7w4KOzkTEIKboMRZ+TCgcw9UuNpTMOz+MknlBJmDji91UwbpL4OTT9Elj3KMPqBGwYwNyr8DJnm
    T9ul39B9VaKiGBmKjUtYZc0+Sesk7mtc+XNL6UEHgGU3mYUeKozkdQHN2brWowx9VwQyJZQ6jM8KK/N8KWM6OfPjKHLdby
    323lBm+QldC03+OUJTSnMgJYa7kcaS7kEj2BCbjr7XBqTcq8RjRIm+WIC0vQ/MJg68W0lhzDMp0Fvn58dakQi0spn11cmz
    zya+7lx6KDOvxRihLBpc7Kc1ivFOsB2FPM8/lv/+WzCMC0P8aNLsRMngZJLDC")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planA48 orders0)
    (eval% Pages.write (rows samples planA48 orders0)) (by decide +kernel)

def orders1 : List Row :=
  readRows 732 1 (eval% numbers 1098 "
    APPeKGIPB38IEPgHo6GJuM3OG/iDS3CSC2X/ZuerFJkVFtqbr41WaqiyeEYOgCDEbO05zerbPGzNCT5cjMT0atJLggVTsx
    w19GmGT/AOWXgKH84NRtOfsWE9fSm7JArw0eoJsH2JqgAPMnuOMtiKxfGWwYCLU/rDbyld+aUziq0X1mK/qEGEuPEF8nMF
    VM+NoBkt/1/HuqMIP5yHby0fA4b4NRtsLt1QGCFMtvTjcLwav9L0qvjDPrZVPemW8d1eaOz7347NsDdoUvfnfLvAw1oSIg
    Kvg6rJndyDeaQFg37avHGXMtgNbS66b8jm7ikutZkUmHLH8/dP/oEdWp1biFgLSBIw0Rt6GOc03Y5kF/P+b5LgG2RPVCZr
    MQAvvVINFG/+0OpJi6ZSemVdextoA60OMek4lMWNvy9WlXT1K8no7WMeqftU+qt4n76GbC4DYnAsx6sXhQ57EJo6wP3dDb
    o43svFVsckIOXfjMVuWOlzwgvUUhtyhEidozsHzbj60rgaiSLXz8l0O31WzaJuwR/kplNkclmp4SXG02s0ax8GXW63h0rG
    SQY7a8Zx+bQc0Mzr7vr982mNhhRIT/ghyOIX5UuiIJuUHBVWqaSBM0ZjB1zj69L789xvMUw3SQWiS+BrfoKiHLJiiw89+V
    JzoJiTFZ1DFkW8iipDx457PzQzdbXHEbSzhpNfqX7ngK6Y/fafpPubHAq7M8W7k6dY4BXlhTwwN0jaC/BwtnMdi6rvhjkA
    XDEnibMk6xHJ4AdiXYOLXgtwO1GINEl1mJewB2g5loW7uiJvC2U40JpRZPREJTqdeyPeDqUBkPcBuyllTjQJaCR0jKfNRR
    DSnnKxnO7zVjGrWnn/jRjoiuG3ixH8ikE60qjxOt4wY20rGiqu5Ksf4NDoaS12M6VVsutWh6hKlJNEBMRdX2M5WQL7dNbQ
    TDyXb3S/uYB91lpUsVCTVGL8y4YzGzAhE1ROU9UmqumNcOxdSeplIxLMzDF/OfDU1KFSUOD9Tog3TzOERAGqRzMqUVzRXP
    UQ6wlvdmJW+EQzejNgShbjla/GjoCO69wK60C6BZ3Ew16PtEhYqTKcuca74xLM9Vx2Y+dOuTpdsmCgy+zX2/SBMz6Z+HY/
    GIlxrBLyZg9ZjT550xTbQHGFV1h+KpzUbOaB0OVewaVkc8F/NXy1FJbS5MygoiQoSpSm6R9Y2y4wUUAq9vs867qj4wQOUm
    bEeTXv7v6aT0B2gR04kWq8NGMP5wdRR0aOZvrVJKEAV0vE309xdOmfIaf9evwAtdkjpvOgkhzGbFmg+rbCbawyYm8bIEAR
    UXBxJqkWPw/WhtpN487VGI+g1h4s7hRYX5TGDPjRMCsdU81XE284QFDHd41TqQV9yTZ/6aayEudAwWlufX0GhGZWrDecCM
    XhpHACMaEH99rnz7LvFHaWJKK67HRcYPaU28wyS6hlgfFpJUzCzY3cB3yiYWZbWiC+iFF1F9uNJ2EUrdaBnvJtnuDoilbZ
    BLbjhKJ+3q09/dq+MmE5IzEoWJ8tt5FXTAJgGv+D1ujtyTNweFuSEs1mTfbwMYBprXyVkUq0BsB")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA48 orders1)
    (eval% Pages.write (rows samples planA48 orders1)) (by decide +kernel)

/-- `shell × tri² × bin²⁶` with 2,377 instructions. -/
def planA83 : Layout :=
  ⟨29, 0x1fffffff00000000000000000000004b, false, layoutsA[83]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 844 1 (eval% numbers 865 "
    AEPJUd9bwtJ1+nq/4aOzdL8jhF5tlPEKNJHCk/qau+yGE+fPAoj5e2YNW0f6vj7JMbImgutMEpWO6SOLLF/XpxEQewjNyr
    Y/wzy4RhkWEG8Ot6sFR5j/7adjn+NBENhNodGJ9yQBcoGstcJBj3zUY2rYQffoO7fuRAlNNlt21gXQiiT6mtDRiqB0Dyse
    M9wcRJEbbohPK1zFU1pZAQpvqib+NIA9RMjViAmGOi1HD1keHXj87cIr9SKx2lH90C7yJRIDZkEzex1YcgyUpevRy3TyDu
    Ad9jj4BTN2UkQpqncq6bcf+2k9TBkJdjx9LPn0GWGqq86SzDudzyVqs5l3VXMTyjs7JW99mFNOJQzqltGy6AAegG4UwSR0
    HoVCBPV6DIXxqRGfnzK1juZWJau764FOHRpJAXq4I5Zkrmj5K0QzajxZyZVQ1B1XmKG9cHtJCaYcTZ/AyVXnyvRoCx6ehU
    WGO+tjPOyj5kJbz9wCK/pLrv7U64LoqxF+KETo0mA41j14Bc1e2Jxpu0TcyVeB5w73Ie5fZRMZmEODSPeDk0ZzJO/8nnyj
    ybGBPVTXOteZ5CUXV4VbJrb4XHFKRnKY2FM2jCm4FRgIIakTJOG/111eKl01bPYLHGBAJcDYnTNEstQ/dI1eCx9M+pD9iB
    ZJQi+uwTnpNeFOBfSlwmgJPAFrUXhhppAXax382fXTuPOC1pd6hUVfxKs+IquBxO1E1GCaTbiaEI/CQXAxt/XSVuu1Qczg
    7/y2shJR+3tKzkL1MUvzoBqlDBA+WrZmNVsudhlEloMOuVdwE7tpdUzzp6325U0lwyMfpuj/yusM8Xli4UJyI3JvO6MHBF
    289IK2VaxCwvFTwCzk5/1iFxxFm4OT9L+yJh1MQz2V6ii3kw2ENoB4bEYZa53Gj6CL4MKxOuIDWfP3bH3luBfHDTMYoTAx
    yQJTVWqig/7YemAVMDdSxvE4JMuVse+OEd30otj+XKZl4oeHeFiDlOmi5MeH6Uoh2P3uhBTkWFnyztyUWulKssCQsD2g5l
    7+Xr9ZUci/StjFIdAAHW++DubtNORRsZugvYS1NMmdfHwbMGxr0E7ni2I8NL5cCHtZgcwFFrsx5Q0+g53K3GKCbopribnv
    IQD1mooNEvvDaG6q4Aq8WAez75Sp8Gl+jZcfKjgkF07A0qs42GY5YgQ9c3CwZOqo6KOJFlUFrmnf3q29x1dEYvP3cmoy6x
    KJ+JI2ATPtw4bRB6MbTbnKJQm7fNR0Cy1A7FEdNc/cUTkQW8Ik0LsYiK6Ur4j6CIA204vS7F6tiNXD7GM")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA83 orders2)
    (eval% Pages.write (rows samples planA83 orders2)) (by decide +kernel)

def orders3 : List Row :=
  readRows 844 1 (eval% numbers 811 "
    ACXTYmCVpBAQSTy6UDzUpPvSHlrCT9ryHtgzfoiVREKMPlFM3iuAVX26mrhLzye9L4LuA+FqushXBVsD0pOwbY9HqubTNn
    Wu6Ht21ObSiIW5Kz0Z2MAEp+PBzRqHWY/ZW8ZaOQwrmQNXF2tvTzqnbq6adKymTb79+VYCcG+c1Xo+XNmVqpD7+aJoNXF6
    ISGN7mvJFaZ8zLGrpA4rq/XMqtaLa8lLMWMpElrUqJq5yAiaD0BTX89vI6JMoWQ2wm0hnsOaewLgLhJsiAqQjX1m77C96I
    tIFJOGSKEmr8aaqjeyxfjvKLdzhtzrxUB2+ds3a3Io7Ax+XbZJGEQKS1M746eTrqZFtGIgH6rBCy1a6/qAAPAZNG5yjhc5
    ELWSXKm6P7QoSF7YBE44uoWBWfcrxE2MbNGOhyT6gozUEoMEDH8qpQ5/w4KczR1FEINbTezNlm2bibmM0NhBGwzJIA9i1T
    lOeFRfZKGMh/WGkIQfprwZ+f1xh9FTCB8lBM/x91TlrTLfExxM3/aMtF3bjMp/mBpVI3ekc5GATLgvU+jyMyliwIEdwX56
    qQy1l2sPn6H4g4QuE3Y+EJ09VArNG11SyLZoILpw6A3RSQhDzZcQklqTn9aYbflKQ4VKORyZfZoF03ddLDxsmN7C0o9cnq
    1GYy8/6Ggo7wltn2VJ3Hyg+kNOf0cbJw6xwCxlQeSoPjJyHxGqvk6DMA3pH6+niZ8o8LFUc0NOUDM4Lc8/sS59hwHHx+FR
    pmo9XSmYFVU+ICmOdcRCiYtnO1UtrVkKR3tHgyh9sCK+vHN5S5wz+usepE9RYYhEyYE8exnUGLEouS6Mckj7h/cDYsGGnR
    KWBi0TdXxPtN+Iho1mQr8519yC/p/eTCMXBl3Vi6MZrWBNgrtvUzVcsajER+BfrECvYcTty1y2H9P4xaXa8j7SEPdMLzay
    NiWt2n2Ae5+BNPST95Uc7L5MYVFuLtOHKvFMmPt7SWzaZyzbW46WKvgmmPfMEImVb+HEcQD28ktAf0/IJDCADwJLjvTUGk
    w+xX7/pvSc29hWDnX12DWyr4/VIMI9nr5u9qZLNH9sqMVNmrJ+peFHs1DPfNcF57UMsqRHA/PrHtoy7+Ja3ArcES8xZm1f
    WDCJ4PR/fNaGAPgQSeccqTbCPZCzsnGMvRVVuQO7KBtm0DDpwplUP5s2DaG7BU6EKISxrwW1QrxwHVUx3UUKCF09u127FD
    g6FXwiCoEEL7qq/")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA83 orders3)
    (eval% Pages.write (rows samples planA83 orders3)) (by decide +kernel)

/-- `tri × bin⁸` with 492 instructions. -/
def planA21 : Layout :=
  ⟨9, 0x1ff000000000000000000000001, true, layoutsA[21]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 103 5 (eval% numbers 443 "
    AB9GgsTDjf1CG5/JIWgMY+lCOuGNOLzQVnHB5AMIMkQZcPgnnarYm+B5IwtR4ijPkvVSSyZ6ppabaehN+R2PmD0Hy7/Nbu
    XXQFQgjSjuT7F2gIuXMYQQAUZ9px9BX6pfVF0cMMu3J+O49GaqVIgvysvDH5ejtfM09P7WKfgT3q7AQ/01P2IFuctRU54d
    Dc1bCegYqjgzg83ss7ZwSBYISmkfmHcZfUPsKOaZNCJdiwtRq7tnjhKktgnJ2Cq1UH81o+d5HGvPIy7VIttkE437camy5U
    V/71PZCY9oS0J7ZAmOfzsG7MESxa8ssy9LMOWRH/xD9KHzloVLbXjY3GGThLBa/8kOWJr5I/l6gweaVAVjp/2Y9adyAUDQ
    jmD5+ErbIDTk7wp6irVMdE6phHvW4hgGoPrJTVcwBo4XVy+K7CfyB61Wl/bD63HQDk23nNefm3bOC5t+F2RtCqWuJKsLP0
    HkyqPAR97ZQ/Bwvxo8/0+rs8lObi2S1HtNFWZHKKV5HTgU1e9nWAH9jcoe8tBmGY0c5hT8Nyo2DBbRhF+mT37RjjkNbOq+
    QBbfLyZGnuvfblJruAEQ3WHWs3/cYolL6wYDEh4KoGEg36NaeyNYC/XMmiydyxFLpxhLgK0KzUAWtWjM9rR8q42LHn1w1L
    wT9")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA21 orders4)
    (eval% Pages.write (rows samples planA21 orders4)) (by decide +kernel)

/-- `corner × bin⁶` with 57 instructions. -/
def planA18 : Layout :=
  ⟨7, 0xf000000000000000000000002, false, layoutsA[18]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 17 1 (eval% numbers 53 "
    ATMR2Em7M4/JcsQ7aBLT2AMrvHjdIkCxs8hEdCGyTD84t+eY3gAcyWPCWLmxsj4zTfR/V9ACB7DfLO6XYV6fn")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA18 orders5)
    (eval% Pages.write (rows samples planA18 orders5)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA04.total.add (sum0.add sum1)).add ((sum2.add sum3).add (sum4.add sum5)))

end PartA05
end Shannon.Flower.Wide.Certificate
