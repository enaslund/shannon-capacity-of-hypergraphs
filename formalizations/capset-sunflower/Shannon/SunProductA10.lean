module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA09
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA09

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A10 -/

namespace PartA10

/-- `tri³ × shell × corner × bin²⁴` with 3,317 instructions. -/
def planB35 : Layout :=
  ⟨29, 0x1fffffff000000000000000000002649, false, layoutsB[35]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1138 1 (eval% numbers 1440 "
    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")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB35 orders0)
    (eval% Pages.write (rows samples planB35 orders0)) (by decide +kernel)

/-- `shell × tri² × bin²³` with 1,755 instructions. -/
def planB36 : Layout :=
  ⟨26, 0x3ffffff00000000000000000000004b, false, layoutsB[36]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 572 1 (eval% numbers 776 "
    CmKFF56bD7thLxGV74wwyKImlJ9TNl++NUWUFsHAutc5mh1M1J2bODuA0/BLf1efdN43fMv/v40Z3MWNWR8MYaEAlfbYDv
    qle3eOMTpFqKM727M3Tya47/gaYLwUCzdzzw/ZyrizwCncCX/NtmQ8Mu8dVVfdi+d7Q04fsViDgA82RfBcBKlRDZw34+tf
    lhsuHk+DX8Ts1F/GCLtW2Hpw0+hWFJFaWs3puIGaDocoR/foToyPVxysC4Sj1/WlYi3ojN9cWRz+JsJSA71jSPw0hen3Bv
    OrCboTcI1jXoZKb21Wy/Upw1F92fnHBOriNXUj6637yDE8NdUvxcpmUUtiaGZJlJmlc8sFW5g3qLwOZfCkR7t5mhj6SwKe
    HRYmg2h14QiU3xqHeXsVtZmD9FRn7xed1W9DDakY1QOv7a5bEP6mQY/0suZdYzbTMrQLHTPMi/tDXtdJlZMKzPMzRK889c
    Z4//SppK9QB91+/K8FJmzpZ41rpICwjUtb+rwr73v5bfPUWEy9PztfGroDTEx49bl2i/+Acvze2WJFPM4NOO4lZvYyQ2vK
    apkEuKS5yEgs0t9kxomktMLxiwm0Pt813/V32bW94bnMX6P7KMWdjGKeCI+4yY5s/Z7fW137VLpqrSD0G4PwBt/GzcRP3w
    +i0PTxgdr8c/ITzrPd2vfw4JNloyk9jnf410AdkIToIx2aEnn5pY9a3UWxD3laYEu7o4IJnxVwiBv9CG89UBBn6TnRP+8H
    8rM2N5ffW1mp9NedIHBJ1kzGK8gA67eK5wXnPzJq8sx7JNUPqH3cD8FYjY5CXMIYHN8hTCTIsvjv00b+K2XODZ2jYNKeqw
    VKMTw6JeI45TZRZ862MbISN5xVN+KR55536TDWW1y3v1PQoJ6jKSYR9iDiLgy5VBHiHiSLaSqyzVZw3UL8eWGqprOFvQCT
    6+HQa+e6nsEEYa2o+g88BeQRoyPYE+zhEdFfWHxg/AM++qmrwYncP67b9xF7vlKpclQZiiJ+cIvNGIOOsaHIloUGyGKs/6
    qU9RLGOZm1Sg9lvV//3J+P+K/N5WisKLxs30PdzWG7u1+z/hVZ3GC4ck9edkjsmMDFyDVoyygsBMfRtuRxq+gseyrOt3HM
    0Kj8cP9pIkS5S/n0fFHTQ8/Xb0i8I")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB36 orders1)
    (eval% Pages.write (rows samples planB36 orders1)) (by decide +kernel)

/-- `corner × bin⁶` with 149 instructions. -/
def planA14 : Layout :=
  ⟨7, 0x7000000000000000000000002, false, layoutsA[14]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 17 12 (eval% numbers 605 "
    G8MBwC92Udz/sI26CxF4H+pvb1iBf7ww8l+yErutmOJimqX0hU0FsEdQf5sKFRK0UCzIAV20OBgDF9yTqug5jFL+NIDOdq
    Kjip/WB3zq+Phed3aNQE0geNU1Iw41OXGZBHTT2PdUuxzR1iqazWe2mskPwYpguObYyaMskyhnJ63Gk+bUAlgESSj0rQN9
    DPERGmRShGhrbwjXbIVQp2Lo/qHKyQvO54khPoSDz8kNdM1BmFKlZPCxX/XHboS6eICmJqeyVKAxOI0DT+Ekcnxjmah+3J
    Mxg+T8iH3uVGFIhA8hw8gnnb/CW/cIsV9n8Z4KE890ow4gS/lcXDeE5NkDj65BeLcNv9/qIj1KtOqDuKKjcyeEpHRP6KSm
    pwgCrhKP1THNgkbhzHwQCm4eAbxmCA/RMFgN/NMMCgG1FV2Hi+l+Nd6vXrRCBAsM40t07a7SBaBZq1+LcC4i2Oo1nUbjRI
    xBSlWm4BFbP11Lm2VRIwWM2ka7y105y59zXi9nzANzCRvFLhH21JLQK97SVh/EF6V58M1/vX1uvw3bcL+vsM/2ztm+8sGl
    O+jv4SWNOLnQFZCt3uxNm44qrAzVKawDBS/Q7g5Ua7OW8DVLQQ/L0g0ZOG50JdZY4ykyumrupmVLuDeC2n+UqR+xIEjPIJ
    k+ZhLm7xIK93EntCq/9b2gN8Pxwp0u+6rABEySx6C+EKHiGDMu02/b9niLegAHMljGEFvjSYukNWtRhwxtYYzGih7n7JfV
    5sXZCFrZ+sizWCoa28Lk4ge4fvGhy6B6RjixqBx")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA14 orders2)
    (eval% Pages.write (rows samples planA14 orders2)) (by decide +kernel)

/-- `tri × bin⁸` with 129 instructions. -/
def planA16 : Layout :=
  ⟨9, 0x1ff000000000000000000000001, true, layoutsA[16]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 35 12 (eval% numbers 771 "
    AH1QAPHKeso7d71qdRLfZCLc3VnjQQLAxQxHgzQmXckNLi/WxVxXtceF99FUucs3VWuKMLbkjg262jGYQa4A9kvDSc6B/7
    aFZ6Wu5CwIfsczfZ9V+uq/LsEB7hePn00tFCn/pKsjE9Ux71K3ZV8XK61I6hhY9e+w4c8HHgf9Y54rhR071DddWDC3g9YU
    zMpQyRnrHTefEKHPzq7Xs3jCQiiaUq+jjhdU8Bt648JIGEinzKaS6NTkB8z4cem/gohxw6PdqyxCx+osRYOR+V+0xkJ5fl
    ZKeqRb/c2pzIDCDAG5UXpRTRIQk0ymwZ/8biOhw2GSu56+PprFFH6mhd8r622HbWIPddo4k2jCdL2qvnZxnrO4lQP2aFY9
    ADc+vL5j+cHI3wPx5ACuVJ2bYwy1Nnls764iQ33tazBs4MKVq+RL8eB687VtJ/tfyUBXNaRiFPWx6cQ2I7Kwzwwhd7UVRy
    dKQSkPylxtZTR9Q5J8WenJCGJ+ANJcl+i50x6aR6DkGxblsIsT4kX9g3ZC7clsmjErs7/swwmB5mM+cPEjdhmsx7eRJ1xx
    pPUMWwHUt1BMbCseIlFs0AyVrcLehGsH66V2M/rOh5weg9mkXffFqRaTI/gCtjLReu0C+lIs3fidOFlU2OTba0XmmJqX/T
    S8n5JQIQOI497qByXx61DX4PRqu+6AXlGk2KWYJ4gbX/APWiLwrY3pa7DTkAk7EbYBQ+fnTPBIy+9vaBeQj0u7Tf5O34PC
    N4LZEYL6uta1O6GnZZtoW3ePNOhNj0IqciClNdI9YmZ3ooYYqxrzyS1AgvhG2xUA9mWUH0K0aH5EcSrezzYzdbiRe7jbi5
    4ed2+P/pnFrFmbZlaHslhKwPJo9hsmbCGa3Xzdn8N70/qI8XoMn+VO8K3kUS2AYJJqA1c3AGMhOK46nd2jPx5yd5Jl5Kut
    53rZNpUSpbbUfcsj6Q/5m0PIe5WCHCi2ublWPe7wmTwE0zBnwx9lGJBUnWdLC6YmOBoDT+zfINjsHUXpkWUBTobSyojg/G
    OJLyu85hZLOrp9F3G+nSbVcihtB89/w")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA16 orders3)
    (eval% Pages.write (rows samples planA16 orders3)) (by decide +kernel)

/-- `tri × bin⁴` with 49 instructions. -/
def planA54 : Layout :=
  ⟨5, 0x1f000000000000000000000001, false, layoutsA[54]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 15 3 (eval% numbers 104 "
    AFnTwF0zwbJgDzWlAmRpG1sk2JPOxfggfSACAGpItIl+tMVxAoMNvCJNWXZ55hOd6FJoRDVsqYRIqvqL7e1J9dp1MwGGwM
    Fuv+SnRcmNsPFbgv3WX37QqEY/9E/GatXW953FObsbZikJLipY2t1WD")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA54 orders4)
    (eval% Pages.write (rows samples planA54 orders4)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA09.total.add (sum0.add sum1)).add (sum2.add (sum3.add sum4)))

end PartA10
end Shannon.Flower.Wide.Certificate
