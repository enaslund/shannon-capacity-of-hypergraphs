module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA14
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA14

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A15 -/

namespace PartA15

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁴` with 3,461 instructions. -/
def planB18 : Layout :=
  ⟨30, 0x3fffffff000010000649000000000000, false, layoutsB[18]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1139 1 (eval% numbers 1384 "
    GaRTAJl987gb2FZXeChuuh+VWCL4cSerQS7UkEIGSQWaiEGSr7WL+2TKfqH6CmFk7yGCo0Ol5DwOcBLpT2RPquMBtMcp9G
    9UI9yrswIOxE+AbPBN+hgWKL737oOgVU8spO2HRsKIdiZ26dzNoCHWVcnrvddHV7/dhFrkKBzlukWHvc6F4rZCyFIXApaW
    VWfK8/ekhmdY5Z0HpLwK4drXicv71F2i8cvOLtgf2U5AOeNkV6jHEntQj5cUrXI8XVJUVjw6xoWvcWmXai77au95p2zZAX
    z3WCOffDy0zcIMGQOvNwTUD5oLtDD6gKfuaVdA/RxD7LQaDymcNlNEjw+RP00p3JAHII08YRCKqxR/n5LTiQyzEZq/s1Kf
    IcpviGyqLcZulzaANg7HROOtPifAbRuQn0RxCFfRaVjm4/llkC2kCcGAf+eXclDRcDG4b3pl68O/nBN1BM/t50nTpUtFW9
    CxjmkXaJqmeKU1+tNuY4MHXmE8yTY6XdaCF3ZVZCcI9pSTX+eZJ4X5u2z1EoyYqW8x7Fso98wnH2mdD/sHyeWf44/Lg7xm
    O7kNze3jvm5Ms2spoYXu2rBxrZfhCRNxNy09qdk+Lnb6M/C2Gju88QlR36KMV3u2ntzVExdAV57hI67aD2GNnc+FtZZt0H
    B+vY30XW4uen9KJ6ILoXXYl8TzwY/9fJRrCsZ1aZN8zDejTyCxhC881Q6c67oVDXTyRzFs3M+knH7n4MzpbB3ow20UnqHw
    SDXh99DuqJ8Pi5hGq7U7cyhyPI7uantNpHwBmxhNISpVv0ZLfiX787mcLDquksZTAkc5KcPZNt9rUMtv0RgjQquKJIdzFQ
    ilBFsJJZxVSmgiXGXLIDNTsaXF/8iCKg6lhObWyGlFs23pJWm/FQFsDUG15YrBf9KEsW1r7OgPChwDu80W2GNJJ/BbptNk
    c7/tmwIOr8oXicEw40BEOwGtaJV2HtS0hkPW7gADkS8hwZTynfRMQqrgeRwMIHtRwFsvECHZNY06PD/sx/1eT5MmtjMdMe
    9M/H7uVLXM9ZCODA5s/Rcnm690dRLEMuogWf2FU3P44Zbv87jpA00OfTaFMxM7Lps+MlrHH4gnSMWBfcWDR39lA0HTlrrx
    LRpZs99/uG/3ID0nykyrghV8Dr43lva5JtbHejXEIJ8Jo+Wq1GsZ1OdnZjlFlDZjaNRjArs8BrfwEDFMDtne9qK1zi8PTD
    B+tcDsB11rcnO4fEmxz/fA05Bz24+7NaGpIZt5MepYcI24DPXmeyU3/vBwluz+Cd0eU5KYEHTeW6maCsQ02CUNY4qD7O/4
    K9fnkLPVKD0lbFK2r6fm87eX5fVxiSo4KFAKO1ub6aS4POHG7d6xqty5rS67KPIgSLekWvz9vUhEXZPedQR6YXLr8z+i1M
    GnIHicZftAAlLDHxLB7H+5syWXu3otIGexLrrTqvQG+4j45ngHyXHCqau6Nt8GGwCs+HZMOfu+kXo8wpK/TRWUgiX7Ony/
    tus5Kq0ZCpEYsiEIs9C93F6TEYc6CGKL4xsJ1/6TU0yzqI89qj2HeDfqoZCfgYFRBqW7QvOvhqNNS/pw3afHNypcMiS+5i
    DVCtfhvriSv4X6SxiCyQGwfSBKJoaBgXpCbjFIXAW5jbrFpoWBkctKoTxnswePp7ixR4L4aD2d9q7q0iAyPInDwDW3Bm4A
    d576nLy1s7lJOPtXwr/0uaxqhCgOpXPOWoOr4D/y1nqqXt8J7dddPO39XOPOKDjTfvzC1xl4j0BHy/WrWqV7+fqzo1jr6C
    f7gzo5ezGyntYwM5j8fEAPXiSt2tXqNHhQXTjHHU5KukCUvy8wubflGhqizMWtDhihMnUo8tzT+tN/f2MT5AUZcSL+UZ6/
    Kp4Iuv+Q/7W36Jg0nGz8lnEQjYCoz+l+SLmfehT2WIlof1Ghg09A4KG3s4jQD3ODV4LNGVYz7TeFNd77Nlf2SVqqyn8Pm5
    S+CqTvidAn9PRxVzDdlUAM6/Z4gEW/sv1rdwsWCmhEZle1DIp5WGQod/LKV/4/6Ua6exZ8hdeIfdCk0TMVDeq9MD6T05RK
    xFjL7E2GXuHbtXyOWiKweNeqMxYfoay/RolVM+59JePHCNYUAlMrCUyZ722QXM1WpSoa01jzDG/fsxxUf007N90tf")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB18 orders0)
    (eval% Pages.write (rows samples planB18 orders0)) (by decide +kernel)

/-- `corner × bin¹⁶ × tri × shell² × bin⁴` with 997 instructions. -/
def planA77 : Layout :=
  ⟨24, 0xffffff0000000006c8000000000002, false, layoutsA[77]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 297 4 (eval% numbers 1590 "
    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")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA77 orders1)
    (eval% Pages.write (rows samples planA77 orders1)) (by decide +kernel)

/-- `bin⁹ × shell³ × bin⁴` with 916 instructions. -/
def planA75 : Layout :=
  ⟨16, 0xffff0000000000000006d8000000, false, layoutsA[75]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 270 2 (eval% numbers 984 "
    A8aBERvWxcfafwAJHp/ngsEqvBH51SgU4LuCts76IKcBnXi28f8RDrzslVuyyBtUYqODhW6ag8qcg/FzIyj/zAAFksIQf2
    lInhrXWn/xzYPwx2K2/6kAB/wYV8hDRvfZSEGrlp6nxGEiIBxot3QlTPLHylrRPeAA8WLSFrJPqomxJi73vDdAU+wOPfHc
    4Zd5zHYSJ/nr0zjevsoLMRoqHBLNJyIVLqOl6q3Ff8oxtrFiaeUqkkBdbvNy+zdBXoim7tGCQ6EsNSiWOK1t0+Y8Ts9lan
    usEFWorzg3/b28Z3RjgP+vPyrQcJirZeTzFH1YkjO6KQh3hOHxNaeBpn8xnAPB3Xf7qT2s9v5DPRy13WM9iqQjOUH6WTh9
    8ucax2xupHt8I9SqDsB76sEoeALKsIHIkhtvU/km4ZG8WMB9FnfEBQTqELWgm/CHCYuYF4QhCQC2kzFwU90F6/U1qELPHd
    FaEO/x3RmDsHc2Eou38Ybw5M4n1Vs8C/2osUIzD6CwWxCEXw2tz8U48tqY+illZVkH9ilmlkqWxdi8dfkIxd7jE6EjEXP7
    B+3eTCr4VBWpgsmRFc08WFWGv+lsUtHQAJfDCXk9QywpSbQEsUNq224CLLkWQXhj64FDGPdIcGIju/9gqtE5QX1pbiSRm1
    IH5o8uTMPaIMbS3pqaOryiZoOXm/hBvGCU2dN+1Tk4jHgzCPf/zlFDpxiFpXAZb4Y8YSya1/78AXtJPb/b4KVl4ifJxCDV
    VBiA76wFf85xlDvj6WJRsA4HAG5EHqHuDsZveo7/mUavm/zgAsE9wSJ4Ta1pIYNVY79FY5K7UYSBysKqW5e8v+iv7w1HF8
    KkJB8k3zKb6u5+16kze9EHhde3+xXGVIeJLJOVVzcMraUMDVS5WVuzde52YcBa4RonULuZnr5VXE1x1hoIx3y6MAf+pX2l
    bSg/oC/NKB66/FQZ4lPzroloUvEsp2PkXJ++66p5DORbSH69le+NUWJJMhjLznzmzCk6Nfwv/X6CaG08MeSByOGVqabV2h
    TOKtkhoQzMKxHu/qnVN/RAJ+atnce2C/2h9l1YW5yUaX4pKlZxYUounwCmFFoZChQuzDf1aZIsCMBGumHu9Y8Plpy/Y6gV
    E5bNqYh39N/OFuzMm1ZicUZWo7wtG/cKQ9Ocjg8l51sMSWOsAPQWx27lg6o+6iWewo4M9lNF2I+/q6B1QoVfbUP4bPdpPd
    SALthFQPAEVpMbd21fcLY1Jg81TPKgO1eyAACUexgoqttwscW4ZcOcGtSbG")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA75 orders2)
    (eval% Pages.write (rows samples planA75 orders2)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA14.total.add sum0).add (sum1.add sum2))

end PartA15
end Shannon.Flower.Wide.Certificate
