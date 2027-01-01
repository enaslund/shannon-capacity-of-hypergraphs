module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA22
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA22

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A23 -/

namespace PartA23

/-- `tri × bin²⁵` with 2,821 instructions. -/
def planA27 : Layout :=
  ⟨26, 0x3ffffff000000000000000000000001, false, layoutsA[27]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1107 1 (eval% numbers 986 "
    ABXMxPKs3azR3FPyU7BhmoNZXQvb2P7VobgBQPXccYtmQXjDKq/Pv1zl6rv5Y31qvOLBFrWsdiqBBWvEYkZQAMOKttS3UR
    aG15MLAP9fWwQaGjKqW8Y85tnZdnxao0gEy5DbKojcBWK9R7LHBB9gORSyEOj/Jyj6LJw3y8T4S2+kpuE25PMwaG1qPF4T
    PYpjlFtsqMb/s6FnFVodGBItfa/0AtMTEpeBERT9G3lul9og+gdQ+BlBpAwlMEvxg5d1fe5rpcrRtRDKIYWwASr+33TMh9
    NxK9MzGQYVIMudSS4efobymrrAan1oBOGF+OiIZf5EgKmBV1MYPBzK3k894HJwWGMcd0mOrHS4NmEOJQ+//5rPvUAMoBZ+
    TmYo37Sa/x6A6F1+dj8O05aiS7ZgOe72IIum5BaSu/jEs5ksh7/2SVGb4KGqbwELEpZ49YKFbeRM5RADKOQltNvFLfQ7jx
    ZLB/NgLSnFaxDmL4EL4H4j7PciTC9W6jRjADY7Q7lWlZELAMCKIqgiy3c2ybYoXrnsZ13sBN/0gqFMb6hwbtWnshLOqq+p
    Q4GlX3E4gLLzLHBaT6Tin1SYTdT3vtBVfsHlfCCNW7UYa/2JLNT/+TuIPOGrH9PwljMNdl841QaahO5XkubWNEBM7UxHVa
    zditgEXAVRPo2Usjvx4doMMDbNRUhW7c8YS5nJ3WZSYwN6qQApoBlRZW0oi21vabCJvYTiidfJ1io39VqfW9fs0Ss7r+d/
    vL/HFB3i9Gb9qqr1GNOTruB6sgo5nkVLDUp5S72ziWrYxGoXqHP6RcAmlJccnb6pHspfZcL0NASFQJCuneuXk6foz0zMjR
    oingU6MsP6euWvVHvulXvD4ZO/DT1BfgmvhScNvUmkzgUmTwS31LPH83oArva04rDI3aVpANU4A8+578ubg4b1cxz644Ao
    jjarET85UQ6kiTuz1gzroS1sTtz64Ayg5S8FVSl8ZsnUMsWKUNqQ3DLPK485ncxANlHllEv7hnoLeoPQZbfWtmSCOhXkSR
    /kjcQvTyIsUCsdajEcp7FRuirmbsMf8m1HcEfUe7Tfxcd4U7oCyogar7iyNcfSNRvcR2AoLEU0WmTYK9G182V22HsG6tzc
    VCxCdpY6JwBPyY4XyjIqSwGHSFVOB6tk7kxq62soMmt72BxP7VENanVIoIFw+XS9CXnSO7a5cSVO2zeQU9nNUnYFg55ukg
    Xrv7GUWXDIKV7nHVXh/mpbBME++LGy4ZA9FyxQ2DeKhr6GrCmbKdzoUTBM69YCm5qI7pXncRWbqveB0FKFWmbCBCmMqOW7
    Uhia1c/uyRdQMfis5dKAsTBy5lhOJaB4b9Mc9m3u9E23h2+5uuqFIxxIPJMWy4gCKDAW7JtEWY+a4t+nVpyAf9kzq0dhFW
    3i1bPuCtfU5sDabGF1QTmSjFdzOAYiynhySm1nBfauL8wJbQ1mcBmYP7ej0T5aUVECbJJZL94BCZyge0vlf8/L88A5QAY7
    oqO2gJ2wZxpP5ERo5JARmQwX2jRIzXWWW+fOmxX1bcwoi/+94kvIoFIwI3pyI/svT7GLcoobDi6Rg3zS1Q5iBESoUt0+aN
    MXC5LGTHKfaBSVU0UgZKdm7terwgwazhhGSJOK0bC97+sbHgaywwlCT+sqgE0Ef1+mtly6iFWDp4TSYH7NFh+oqJTDSIc")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planA27 orders0)
    (eval% Pages.write (rows samples planA27 orders0)) (by decide +kernel)

/-- `bin¹⁴ × tri³ × shell × bin⁵ × corner × bin⁴` with 2,395 instructions. -/
def planB6 : Layout :=
  ⟨28, 0xfffffff000000400019240000000000, false, layoutsB[6]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 726 1 (eval% numbers 1092 "
    AdNIldzQ7NI30LZObfXDf8GVZ18J46C3FEEyCbJaYtP5Njp8y0k2oJCcfhKPQz8MkjOyQE2x2pNDqMLcGPj7shj9HUQBMt
    DrJVxAxLIGdLr10CuxVVxLh6Bb7dZLKpbELw89dgA9mzK4/F0byQwXfVCuHCP5YYWjmjbzxALTTTJrXc/QOtWGmfelEeHn
    oH2R1GOrfeuVwUsMwcIVKiH5u/r7VW1lv2YfGyADPnwaBidFzPGvAO0aTBg4Dte4CaOI7mElSQVSffeBtLkXVV/D/7VPNt
    V0YkRul/FBN/+ncD7GSuXuYOolKti/rIp4owrGM4SRJRKQkyH0SHREN/xldKt3AwIopfD5KL4Ga7LM6fSVqbyzCvpbK5Js
    ginDNShBxAIkTv/CiJGxxUgzgCygbwmjiKPzhhL+rJeejqpu4tRSQRHtaXz5/k80yuxvN9ZHx2sGlG6fZCu2mGuRH51Hmc
    RV9vdwHAwuXRxus3HyK1bfpAEczTztZKXbBRL1AKpE+8yH8hdviXDbJLNhAhPs8n1IwSu74R8ZOz3fCETjg7hcNAeofQS9
    +N2Kr0LvT2+0BASzODZruViqFx3FVJ8evptku4L+y0Uvh3e8B2ZX6XhaeyffuD3mkqNlFnrkkGfx9VLzqyNZvc1eo+vMW4
    Jx6VoTbIof6Xo71irXFcE0hB8cg5qQlJCUHiIHFTalinsUj4JGx2gTPv0mH3LByIY1iQ7XU5BNDJAsK7X2tihowWdWHevQ
    QCcTdmEVZPj4IhkCvuo7pEXPOJVPCAi5GY2pwo9GFT/NwYc4Xys9ZkJOUdGWlA4Nhr9RXbVgXWmKG0LvZMO6nEH6kI6nXT
    OKDbJdzQyba21IBlvI3c7FdliyTKy7YYCGLitMwSZFDjlZLzpO+0u7ja4J2I2L/82Jl0+t8TIFm1CckdlVUt+35NkCiKB5
    av2K9lr46cURWXeQ0tv4KxVVDDYNNbYFPpYsNr1I+BheVXN8glCSc9GeJe5nbTnxs0dU8XarciMeihcfsDKjhiIkSg6bII
    tRjrnQlH+/Z/86Ah0Qlvo2lyg8TWgJfa+NI0k15LG8juhn0kiTWvMoMgLgFSsHSEQeY3uIHODmDB3GE1AZ+BwZ935gZk9p
    bO+IA5y+Dc1RY0RnKYwGTWfD0LSynhTiDh2YVVGvAqczB8KJ8eiDUCtJvbY19nQ3bbMIHAmih5KV939gW1O8UeahsFhwiC
    aMwActpTAcPuo2/ybmxOe0ZI1J8OTZ8kUqveEl96B7pR9MGrUElsSb9DU/BrA7qyQJ8bFTN0hsNgD98oP+1y9S+thzO5Xt
    3VsAMZxWXAvYNv0LNxksHb3ZvO/KLnFMk9GPSyN2OavHKAzhBk6Sm2lOoQknGNF1/+n51ZtNCMm3wUHHbYyaoeiZuhW0YD
    ryyPWCDL98wMjukpr/CAUklSPNB8abAC+I+LNxASAAZKjNm0WSzt6+D8vpTq4F/vgEffoeQdaas/ttemG0bainl1LsesqD
    TMKZAXqrBAvkw+5OUC2bDJXFvE0K4fzhovjNWSJMyzB0Kh4IC28dPX2u3FddXe5")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB6 orders1)
    (eval% Pages.write (rows samples planB6 orders1)) (by decide +kernel)

/-- `shell² × bin⁸` with 179 instructions. -/
def planB31 : Layout :=
  ⟨10, 0x3ff00000000000000000000001b, false, layoutsB[31]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 37 2 (eval% numbers 200 "
    AuQYEU3wf9QpT/sRsuhRUO69irrUUbyfsNAJqjQzq21dz5GOKnAGF1JhfKoQ9sHdE2LJyM92BNakjNrVgB8J6Yh2Lq/gQs
    H1niDrGPUnHW5X4WhAhl1Z3M0zulME8SACorKaKtEq+CEMv/3NGSzjsnA56pe7lPqT632w+GSapdHNWS2OotgWE72BD0BP
    JooLbx34iQqR+XfAO/EfoAkz5ysUbLYYzht0g0I1mseO7K9IabXhk")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planB31 orders2)
    (eval% Pages.write (rows samples planB31 orders2)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA22.total.add sum0).add (sum1.add sum2))

end PartA23
end Shannon.Flower.Wide.Certificate
