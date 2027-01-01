module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA10
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA10

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A11 -/

namespace PartA11

/-- `shell × tri² × bin¹⁹` with 1,075 instructions. -/
def planA22 : Layout :=
  ⟨22, 0x3fffff00000000000000000000004b, false, layoutsA[22]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 338 1 (eval% numbers 512 "
    ABsSQ1iTDQb37gc6bFzKfmwVbKDVLOXrYxtTTA3w699cwgkw/g1mHKeZw+kusBhH2BX0EES/PB8XXsW9kG2NSFC++dGPlF
    WCaRbENjy4IB7Rl/OVkVLyOems9hCMBeUxiT0m46TDE9vEu3iYdz4eeECeP18wcs+5AltiOpABlKuaZEUG05ORcQx9D2YI
    PXDKk8h521BoL914DBd02J5USGfFk6pqEfx2PYu9itjksSB1t+9DZfxycBzBDc28Jy2GeVwEK/0lqTnXJ/LbcxqaEC9412
    kKsQ53PmuVX6I2okqzZpDWetp9SC7otIChxMR7yyh/k52IBNhkF7W8/2xQ+Ww8/y0ck+Ds4jCAwI5MPq6rddsg8lfJeH3B
    WON8apf/L+u9UqVVGEShk7iq9GwS+D4gPHIQO8debxcj8A4RjT0GelzF1vDGVHVAw5i7XdzANFacH6WB5uVCW70k5r3dYm
    w7tbnpXy8eX4gQR1er9b0CMLWSn4y3LRj5dPC+kmpRoTaB0I+bkw0rqqvEG7EdYG6sxtnN/hQm3aMWM6UjVA7eBMc0D9OP
    vV+Y6y58sFfR1643STU0OKOZC58SMpjgQvVjPq76YjUS9REDxIlBP3B97x7StOyUgZ+LyX3dkbdlytQwEJOYbhXa62jqU/
    Al2rsEryRAslmoWXc4KuPb7mc+MT1kImXK9")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planA22 orders0)
    (eval% Pages.write (rows samples planA22 orders0)) (by decide +kernel)

/-- `shell³ × bin¹⁵` with 1,050 instructions. -/
def planA44 : Layout :=
  ⟨18, 0xfff0000000000000000000000db, false, layoutsA[44]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 227 1 (eval% numbers 521 "
    BsdBZXkaKd0BwSDCB/WRM9yQT7/aeYfn7Tj0tZdE/WN4XWdn7Q3Ci7ZjMrX0fksXaWnMBmMiz/YUfsV5wCUnwxZ8BqQPVI
    fyCSH68zD+ofQFugLYbDOeH/NAKAKzLR5yt8zfzC4ztZvJMCRnOlOEjJdFXFgzWEf8d9x2DCUhDIJAyVRRM/MWtXWSTT6T
    M+J0poDApo/ENpVPirO9u6NAn7D7MmzNSCoIb44U8Ew+4fEYJ3upFTFF6rb9NYhRMdCikNBYAmpXWWnD8mZ3q5FqOtWVm1
    AKcmD01xacOJ7ZJa7S5ko/S1KUAkiBSYpaAbKuKjCU/5CyBv5tMVS9PJWeQ3Dw/NZcIY98oAAQYK3RzbUkDKT5iJks8Cb9
    AC+hJi4zdwaKf5/58jPbs5/ek2DDnhNmELWZftka2YiMHLWeKNYU2UoO5AuMWtmyIEceZe8sXRHxnmjVWhF42toKabsh1e
    myDRsKPB/SmHjyQT78VTBDzH8QAuzcIHkKqsETbp0MoRjraKtrzXuy0uxnQjJ0e5LRjIdwcwZ0oSgBLOc/rKuPA1y8CO8x
    TqZbLF3G9psXAyXT1VpIq2SoEFFSMNoSlNd8YkToQaoh+D1y4nni81H2e")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA44 orders1)
    (eval% Pages.write (rows samples planA44 orders1)) (by decide +kernel)

/-- `shell³ × bin¹⁵` with 1,050 instructions. -/
def planA47 : Layout :=
  ⟨18, 0xfff0000000000000000000000db, false, layoutsA[47]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 227 1 (eval% numbers 510 "
    ALeKwSI44t0mBNuGuzyJ0ksiOQM8eYKdTftE+Z6ITGVJQWj/S/5Pmyx3OPv/KLHlzJxNvWO1bLdPycoP4ngMK0e1q+8BqE
    5MQHH2WyDNBSK4FxKEKH+qFNAM3Xn0c4OEAsAUZVZJw3Ygp6tfY12gvwyvqmYrnAJhUoSp1H7DfpFFh30Uqve+vd6zlOta
    3ONoQzyMgmN6kPbgHsu7CBWl7s1eDSwBUxpNXFoF82uvWbyCX+2/4awgn5PeFl443mjzgCUaR/WRhAAa5Riz5v86nO2Hz5
    Hn9jSbbzq6C7E97rRWL+rwIx9/8mADgIGXAJkMSL0GQir9qPjUqW186z8HhaNayq7iCFzqkAnoijuAYO5j50JH5y/qfs8G
    p73o6lJDa0MmliWsbff2E6RqOehVere2QgQ4P3aaeLB9Ijpu8xGjdvQZ555fhG/8lrk9TO6EPkDANN+LUNMlIGg1XLpRVR
    /LcTuBtMj12HnutGnkKQSY0AnK0VO4leQEDCfGebAwZ4v9oq8MjRHzWIgws0Ub6ypL+r8883pLvPeVkm3c2MJUZ/LuJvXn
    O7ePGBZtavQS7zsOWMqWeTwdCZc5avuB9H+/y")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA47 orders2)
    (eval% Pages.write (rows samples planA47 orders2)) (by decide +kernel)

/-- `tri × bin × shell × bin × shell × bin¹⁵` with 793 instructions. -/
def planB27 : Layout :=
  ⟨20, 0xfffff0000000000000000000030c1, false, layoutsB[27]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 267 2 (eval% numbers 959 "
    DaBT7IvqfvS8DYghjvdzXP6rODdy6nkAISuAM1iwlCsSeTjNaX9LIFJC47PwP2/6tsgpkl9LgfwszHgG8AV7fGqgtJ6KM/
    i3AAukRCFPaN3y4muLg10gjDvnxNZ4hz7IqdZcFZ9NbaGWLyqz6pX6WXWtd5Qpuo3qPVIOECTvQUM6SiXCMY7BwGbprlpE
    C4jfLPCOODUUZf6/y437bunDNgg2Mj0fTBv05zfruOILS0IoFPNzuv+m7OW/nf1ydXMCi6iW0O0vnVOgU0maYVQEu7L9+M
    b9fwqAU+bYnuaFKscHvdv9E+t/yDB6CkwF8pAYPkKZufYXKBOSUVrDmKMTx0foPGllJ9x9RBC9WeOjsPUsh8iZgGxRFbS5
    0U6KcCq2KznvUaLAjUE2hSmyHKL4I1u2cl++yBOrPbL34kx5EuQAxuVwuT6ei57kVbmtU0uSIDowyK0nuZCEit84fe1VhL
    TU7K2Ii319rYob0F521GMsRYDpIMi/c5KgG+BUyetxz/nyQHiSmPynQybYVDeFT4twklHxoDRKkRdNDAIkXTe+wOh4CQtc
    vKACy5GCZTGM8Ro81rTnFjjo99WFJhfc/nGfPQVaqMiL0CHmCM5zjPkwNOdNzjgOIG8+n+kb59HHDzURJlEMo7W1q1zjGC
    hy5ewbkmhKZcxWYPz01ZihmDtNdYCfvh+6/vyMNdTJkRNbKCcsArRiio3BQuuzdTzaz5Ufep3MwAzbez8VbvB+ZVgMR8Bo
    P74nNezi2eXmg7OuKdP8Ij0SMOSLUn4K7lbD/eW6wmEbxSxfi/kMuOBTr4OZimrQVPYf8+AOA180nGq1n5Z80xYV8pEdEo
    RSd0vdUrho+RkrSGkTojH7VPUojWtGwXbBZ8EQbKIWbSNExA+Ws90C8mnAkOrV1r+Jsi+h/gUeEO53YyepgdtIObA/LcsE
    IWjgmHW5drgCzvndRNAw9STSEbu7rW3JzZBqZAcUE1s6tw7JOMevgh3DdDyv0xnVJZLYP/LHt4b3baNPfP38bkh1T/aTAy
    DAlH3RUKVAT3Uz8fIgJyERrbWWgJYrvXoVxKJREhBek7u89TqOrF70rNvqLiDscBpxMYzZB7G45W/N7+T76CQFZhAk2ZQi
    Jy5LRwALa1sNQaky69I4ZvANYxWqVC8prQb4SgS1lQciib+PG1MmIEtRFYwhwntyG4+ANnRaW0TwvJfXBLV7aEBETX+wIx
    +IMpvPTxVTQZk25+bDJq25nRvxHHtuzeq8S+jEPsGoZ05l/DsHN9sDA")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planB27 orders3)
    (eval% Pages.write (rows samples planB27 orders3)) (by decide +kernel)

/-- `bin × tri × shell × bin × tri × bin¹⁵ × corner × bin⁴` with 1,004 instructions. -/
def planB14 : Layout :=
  ⟨25, 0x1ffffff0000000020000000000010c8, false, layoutsB[14]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 320 1 (eval% numbers 473 "
    AMpNyR8+26aqOR07ZCVUx1MUayeJMrGyvk62dTyvHqHQQIjjPdt4NHT5jab37mWnP1rB8ZkeO8PwU7uh6B3uvvzRQ+/AwN
    gRwlC0D0jXLQKFZcLpVLyAAITckBwXku03V8uVLB4xCVEGQn+ohK6enqZlSwOiVvbtADyKdGbXtgrKyH5X7tZwNdu8L2UL
    fbBB8q2Fam/DdPPsve1KlcMNVOgCwM++PfI+tShOP+X/2MRmG9fHI+4VH/I5T6B1sSztxl57ec9QD44LCREAfYQ707VlV9
    cpPOLg/S7fXohBt0NR6TJRpClRc2gu4MkFXGBDaU7b7jzPJ3RiMNg6hy8PtZpUXiFnNJKQuZLvIZHD2s/weREM2PGg5J8X
    P52kr0KwT2+XPWOseyrKnkTHXZJfDrjiYZ/UwJGBN+EliY9KvehAaSN4V6Bul1fzr8pnggy096A4b+93eJOw8hSMSdaThe
    aC8CwvqK7W8OQowJRTqMK6LDJncSUUfZY5SNZWPYwBgjIlZSZYXT4VaGiazIojpOCu6lyWVa+xhMt3iac31RfKkzN9ImOW
    tJbcTxRJL5CSw8eJRctsBqkqdXqMo+XRAO2IUAOOj+OY6F59cQhrLQuMlKlfeR7t90gEBlghwSFTLLQ35xsh+VPA6")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planB14 orders4)
    (eval% Pages.write (rows samples planB14 orders4)) (by decide +kernel)

/-- `tri × shell² × bin¹⁰ × corner × bin⁴` with 407 instructions. -/
def planA74 : Layout :=
  ⟨18, 0x3ffff0000000000000100000000d9, false, layoutsA[74]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 100 5 (eval% numbers 820 "
    ABRHDmt2SgLwhhx96HWDoHhODtWuuLmiQ3uEEhxPgNobnnO8DUnKnKuPjO94fSdMlXgDkvobye/Z9eJhDOFb/HuZbhse5+
    fwISzX64ALONkVypFrF9VU6fy/D6e1TYN/oY2iDNLf1tubLBLbU6dNLUHPZF1snquXLT7Wp5w8e9Xxj9uAhenF7vRTVmeM
    HEwVsFv8NPFDfSGzFPS4NW/GQi5wtS1KKMcuBcLKDbm74A48tFjrdJNYsJZbgh5ifAqAfikru9GF750kJiIZrm9OhQL7EY
    AhCNswZTmXVPYBM5AYlLh/S1fFBQ2ZCtF9ek4Kb8KcWiIFyfmLibThfrFdqBQPBNNWk9SnbnpFCV1+EUWzP90PxDLvekre
    mAvsVLlE5/zBx1+5FJ6qJPfFMP9zzNNIBYfJKWzMgXmkY68xJfnG0d2U8R+YlsvTMXtgPZBYt42AsUzDdmYtCoKJj9IO5D
    cGCqeTP7PPJcAJ/2eQF5/Uc24fti+8+8BF3MlO/fPBmZS8s12sn81oty5eIUN+BPMoRDF+2BHTvbqRMv3M3vUILo5uZL8Q
    6hbGFx4HqOPwNAPB6qmiP2g+Xnj+pYrQYYQoa9A45u2kDvMilvRbn0fRDHhJ53PFw8wmaFwFt4Og0PadqoeAqypgabGqJY
    AReFTlO+ebHle4SKgce1UJV6WQmHGXF9cE6lNl2hmpZSYGKExsWRR/ZB+jr9o78GLlXMtf45x52xtdlC491PcjA/l9687/
    /AH1T+gWVRukvtperToB79x+nXTe9MEFOIP1a0nttqxVHy8Pc4GAtfYWEr1scwNOTVrp5FL+vBAoqN0TDxYUF+nc41KkXh
    2wPBh8K0guEoKnqu5q7gLQ6WlD9L4GIiZCRmH1uXfuw9KDeFv0w/F6iv0+IKrElZS2x9r9YoZZe9QV5ZLws8lzh/f9DaTg
    vURYTqg9N1QK+QtqiA0t80Rh8/thGbpYpalXg03tuRD3KFXUC+L8DNNqxmqqt7RdH8+ZCBHrIWTQkaQxfeWw4omBFIuCKJ
    IOS0WMJXgP1EP/HJksWAYBzyyGhEwnwvhCrSI0Itj+dhd5UMS+/3dJc7fs48vXkpbo9tbz7+M5YzKXLInAG7sIRgbMF94q
    rFlgHLmx+TBRdHSqSykR6+dCVve")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA74 orders5)
    (eval% Pages.write (rows samples planA74 orders5)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA10.total.add (sum0.add sum1)).add ((sum2.add sum3).add (sum4.add sum5)))

end PartA11
end Shannon.Flower.Wide.Certificate
