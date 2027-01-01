module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunContacts
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunContacts

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A01 -/

namespace PartA01

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA3 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[3]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 132 2 (eval% numbers 290 "
    AcWM6DIDE4rlazWIJtqzGQi2g4oqfugo4zUgjCANcoBCm9V9F81Mq/YQ9KAkC2QeAEWgO0OX/mUHi4PLrWgR1pdAgh7IPf
    fYBhCm/+CSyFaJPzCxrmULHuDzbYXqAFT6Cxu6Ji1mU7SBBqufZh3+tKjhh/D+xlsAyNcOagYGAPLXSNl/iO6+xupPkRNf
    z/ueMFNoZhBSRkRUEHFWNb9xvvEuT6BEqd972kmGCri8w6BaTmwVmHbSp84Poa4z94VSzoMhAD8+XuuHbQDELUMQdktwSP
    530fUJGCdNcFTSZAq/NL20DTvfhEreyc5rVgBuGBzm90Clp0hdt6ijDCPt4n3HnCuRcezPX7R8NCTMC8Xppo9Mb4BwxJOC
    ptP9qASFOj8iIzeljOz1SE7SDEO23Ltjm")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planA3 orders0)
    (eval% Pages.write (rows samples planA3 orders0)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 895 instructions. -/
def planA5 : Layout :=
  ⟨14, 0xff8000000000000029000000000, true, layoutsA[5]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 129 2 (eval% numbers 229 "
    OgWaF5yGo2BopC3Md/QBAFv81gtel4rWJNf9Yk/yufNsP0tj4AbGPEf8XiyBTN5mSPmM8oRKtzveec5WQmIL4JtafRhLb1
    lN7fe2IUlZ3iz+EL6TUQRLq88rQ8aI2EHZDAWdN8mMvR1jUU0Mm+HJwcLAAGx1exoTOrg0XMmNplNc3yYdaZQ21krOIAvL
    izt88Lr6P3TxFM+/UKYcdHrL9ZCDgMTuhTH+lwpTBCMFsuTk2fGduwtvyPWwafZRR5njexz5SgsyMTMotvpwqC5jz6ev1T
    mwvOOux4tOU+3RA6ptbcLnVJLR2CQF/ytXnoPo2fPPg5B66buPLtVmxAK")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA5 orders1)
    (eval% Pages.write (rows samples planA5 orders1)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 895 instructions. -/
def planA2 : Layout :=
  ⟨14, 0xff8000000000000029000000000, true, layoutsA[2]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 129 2 (eval% numbers 252 "
    AL2dYDBDuYLQso46WC4QAKzcABYIjLRaWOrw+qgw8C6bxlBQsHQvKa023LWIr3k2Uf24Aqi7EMy4AwpO9gq6yQXVc/i1fZ
    peqB+IRZ9HTJ60N8fTuqohaCV70R/jx6p2HgOOhdIwNfPJlkuCvZ66wt/1CAAMjTDRyH3TgWka26ALtCM77zc/HqlbDJou
    x4AkdTe0S/8O84tOCOU21TzQL5aCC30VT6kWx+I1zKEYvE1O8oFAl17TDEB0xZg/kqXEtzsRfKKiukmYbryVrOcAqcy4+W
    cm//Axj+BSiNOq2uHghV9IrszdqXDCi0SRxKrHq+yKqrY/A1YEXrRHQ7Ex5xYubXzHdnnnUdpAJelezAFRwPXMwH9")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA2 orders2)
    (eval% Pages.write (rows samples planA2 orders2)) (by decide +kernel)

/-- `shell² × bin¹⁷` with 866 instructions. -/
def planB20 : Layout :=
  ⟨19, 0x7ffff00000000000000000000001b, false, layoutsB[20]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 299 2 (eval% numbers 414 "
    NIfZ2lQ3NhhW8fPFE32okVtzUTS8mjSzVsKJnBTGKSLSpOPtnQsDHlmMrK6Iofko+ykkTnLdR74QANLn5QXgbIVtBhIGQ2
    0MPNhwOb657TnLpLAmipn56e6aeocQWK2UajkHGW6Zvdg5hcKzAXSoXACMYDEQT9VAATZfhT2rUKhX/NGy62V4LJZ6h66w
    6JSePXuZPGh2CeqmlwW7e8BuxcdyHuuaq2NAOnKSbfboWRLZrL5H3DsK1+aT9oWT0GaB2fpUeAlGIuD7oORzFXddN/QInj
    I1zgkOm6CcFOLcsC//vTJF2Aieq5Ojju78O4OSthvCABZUC3coD6V8CDlCPXhXqS9YIt+KZSJSUAVu3nKobii6oJkeyQY/
    pBJul7NNS8I4wbUvluHVJP4Ud2L/BUD7RuykuNIwnEjyfCM8/K6Guo1NXgKxd3vcuWjewumLcqVxAuskjUtUm2bA7Hwq1d
    giBJ2rzIZjani7ttbq33N3i9Atn/2u6+H+i2kwdHMOh+WXgmpZ6iYcEPWN6/VS7XGtjsY+CZC10KvEsPXqPn0DP5E3LcZU
    ngP0NWr/81QsHbwch52Bl/7ZTyKPefH33c67XWKOML4hBYrNNnju9q/B6zhQB9DmZzEskxQ4mUIiLlExwqxdAmJFX")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planB20 orders3)
    (eval% Pages.write (rows samples planB20 orders3)) (by decide +kernel)

/-- `shell³ × bin⁹` with 836 instructions. -/
def planA30 : Layout :=
  ⟨12, 0xfff0000000000000000000000db, false, layoutsA[30]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 200 2 (eval% numbers 626 "
    AH0MArB0HbJcgKvzOIPwEP5kX05cZ6R3AAfnDUEekzC0Hvpg57+fSHksKe8fCDs9vuOY2F8LcrgumgteNdiyDHWtBLveXv
    ZzlRpR1HDIAWiMaakWO+yAXnT1CNgujzhNDXKIKkLVvllyUD4BYOthx2Fj2X171oueSLmw6sOrFWd1ykbohMeHZHvx/GUi
    qV/IRv5mFzHhUM4TBcOm82SO9UkwsdDKLuIygNEtvfrWHH2dOyih/56pVaet80yGxgnm+RlkeYF/YUat0qPZW0Q4uiT/m9
    ARsaeQ5oohUP9sMSLi/K43qDPBo7jE/1VNhoWJu9yXr7KuqZSdPa+JSEttDUTH19RkCMwsohDz3ABXCxrshFJ/I7zYJT4P
    Deup5m4mzJD5/bktODpNtNJUxHsKm0otNMz56bjhHE4ILya4wh14921KfV0qzm3H08mmZ8twpLPI4Ah4a81WJmEOPdCUEj
    Z+FF6f2FnCfFraxMHs8NiWW90G6fz4Fz93KOUkMNsK/mScSehIGOOzxao9LHRSE56YSbcrw12D5SltD7XY0sTng83K3gLO
    rSxulDMb88sb/eGeDwf82wFMfh8BnRfO4yCaymAZG1IrAzO8cSoMfuoB3vv2J0JAAXJABCTxY3c2mNHD+6gfG+DiZtMNDH
    ntOtc+2S9+MEECpq/OR7qlw9xtXtz7kqyvlkHYgiXMbG92BC6oslZIXQz3c2yxfmU1Texy1BsEqSW+5DJwbYIoZqHBk+1z
    0dAXQY28PyS/+PFyva8a9eM1rCed2")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA30 orders4)
    (eval% Pages.write (rows samples planA30 orders4)) (by decide +kernel)

/-- `tri × bin × shell × bin × shell × bin¹⁵` with 793 instructions. -/
def planB22 : Layout :=
  ⟨20, 0xfffff0000000000000000000030c1, false, layoutsB[22]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 267 2 (eval% numbers 992 "
    AAvJgDQxRGAgzYu70zENt0BmvFrdTakXrTmIGu4gKO9mH8x/r9TksfvLo7mU35X7eJHLmd/RxcfMfgAFPR8MvV0ie/aQjl
    u1uwTvEGFJG9v0tdYBXCpzBtPdASFjiNkjzo0KAgpHg9xIvmczPQmHIx5J5E2+Cn2U0Gf+eRKsYaICQALO2mxYGFz0eQIc
    DklaB1Rga9S8d62WVCJM3Xz6GAU+xU/E6Oaxh1k3EgKBvBp4weajs5lyniEvuR7+krDZQvcLZgQFVY4xGGvRCY9RLok10t
    268BI8BDisDor/FlcYogYcVJbQrodNkyBVITO119XSKhyLGZQyC1XAMrhi7L628mJGtDmd6D8+6L/eIqLXKOGEYUk2a9/E
    YPI3lugAPVpFFo7aMFEIsVuBFxtiUNjem50bkZ3JHDmjFhwlXz+/KSlJRy0qDKBHQy5TQAGsbTGLe5qIa75zDX9KKQvbDG
    6qqoi6E+xmUTnTI+qTQ+/cE5OQ63lGx8W9KrxWIb2gXUSIq+raOMh7p9SkS/FPlrNIZp6Jh0FPGhYuKv3ZBzqhWmrixvRB
    ekq3eRE38q+YZvcCr7gkCwL4qryUhq8UNet8pr68KuOcsde9qYJrp03Azca9VD0FD83mgY5/GukhT5OWewHwTgmZMRs8zJ
    /aBLUyiyc8yuIhuElKb3zb26SuIJRJkKFtIC6o/Ox3FziVWKh/GJjlUQUCkeATWMGXLy6KySkCbQriNlJc1qxOMbBSWCh1
    5Rh9ITW+AJ43lKLv7Y+uugY4xqM3Vu/+oMp9QoXyzCKBFgiNbtOzSS6OkiGVv5kVK8/tmVi7kr+twS1C2xLWBBdHICgOHu
    4ZC/9dQX54kuW5cUKwR0aXs0aaFrRRtwqcXtIZj/ll5MT/uEU/PJB9fxfIx0QHZ185atgmByyFvV4D2A0Yq/t9m/DqhWiA
    YSasYodKGcnhhbjhiYgeY/w4JaU9yzp4ltMQMoWobvSdGFyu9Uhp7goBeqgoHKL3wqtM2QoeW15AqlDEjRZQ5ymIaZAcC4
    S1XRK9AUkbjhmSteptbNMyO8x1bTWz0RQn9gaT1WbIEq3QaNUiVdxpV/RJnexqi93UI4B7fZfU8SfMa7DAf6dyx0QGJHyj
    NbxsN/aaJNNo9GmJbHpCU5eYIZCOaaukRt+WdcLzqIFkHxIYIqdvr4+xflW+R6/0z+Osm/WwqW8AOzoUQWOnwMMF8LiYWo
    7i3oFmHcYt78yiNxPCdnmuiSHshJYKiLwmFRq6cnlW2y7b5uDCmjb3Css6G6xoQfN/bP4v73swxMoIL00MGEopgz1opyd")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planB22 orders5)
    (eval% Pages.write (rows samples planB22 orders5)) (by decide +kernel)

/-- `tri × bin⁴` with 62 instructions. -/
def planA20 : Layout :=
  ⟨5, 0x1f000000000000000000000001, false, layoutsA[20]!, by decide +kernel⟩

def orders6 : List Row :=
  readRows 21 1 (eval% numbers 79 "
    AA2OCMnNIaisqtFBxlJWfT2tTBuPjeEeM1QLT3iDfh/2bTA8EMKn296CVA1mHquX4q+pAb5sA4vo/t/n8ioqirzm0ly")

def sum6 : Subtotal samples :=
  subtotal (rows_ok samples planA20 orders6)
    (eval% Pages.write (rows samples planA20 orders6)) (by decide +kernel)

/-- `line × bin⁴` with 40 instructions. -/
def planA53 : Layout :=
  ⟨5, 0x1f000000000000000000000004, false, layoutsA[53]!, by decide +kernel⟩

def orders7 : List Row :=
  readRows 10 1 (eval% numbers 36 "
    ADQSQsCXql9YqdXlI3n7A0gSTzzbWPi/Cdn7WUt7WVAXsPpB4cyTg9lw00w")

def sum7 : Subtotal samples :=
  subtotal (rows_ok samples planA53 orders7)
    (eval% Pages.write (rows samples planA53 orders7)) (by decide +kernel)

def total : Subtotal samples :=
  (((sum0.add sum1).add (sum2.add sum3)).add ((sum4.add sum5).add (sum6.add sum7)))

end PartA01
end Shannon.Flower.Wide.Certificate
