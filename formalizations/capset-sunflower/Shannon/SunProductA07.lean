module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA06
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA06

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A07 -/

namespace PartA07

/-- `shell × tri² × bin²³` with 1,755 instructions. -/
def planB37 : Layout :=
  ⟨26, 0x3ffffff00000000000000000000004b, false, layoutsB[37]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 572 1 (eval% numbers 576 "
    AAmSil1aaxdrZdVmRF1ydVOOMwF7yFmb7YgWpKq3tMzUBF8BU4ySJPBuEAeT0UuHB9LlQ2wHR0kRXU2dgXOUibXjLT/piw
    S7JAS74EAOJ6azqZH/SDFj/dyDSStalwo/G7Jq6vsn9jhTUAxN1r0PCefDV+jUKre4bZV5OZyyLUTVhhtmuuoLNZ6AmDoc
    7mmHBJgcFGSG6HdrJ9vdHxwQycK1Piyuj4A2lI1WbtonEyBVU7Tdzx5zCivua7kbzXPMUsRIOZPQjBBGX/cWJwDYPNo7Xc
    JLarLzdJF2FWgg0t0nGhgoMsRpavpRnWWGyMm/zHvKQTWoRvisp2PbgiPvHAJLJ7w1QGOFosVFBrCx/lf8TBGrSc+51J6o
    YFz1nHMC78utsf81bPoUvhZmaZZG26ItOkuzPXvmkRjIWEBhaVGO0DhwkWnSZ9zxrMwofQ4BclTFU5hat5vbU8MLGE28Qx
    eig9xwKtBiSREiO9kVlSoit1kV3/7F8TZ8a/P43vFaAly+n879aJ/6l1kENRED83GnuoEsFv6kb7WHoFJv5IaXyp3GbKia
    meJL2iuRL7pJ6h+D/bcD+9GQdbV0EpvAHQuci0s/a1pKlPDCdubZm+4l60DKWN2qF2/VelcIqM05bTN2pfzYlHxveU1xEp
    oBYXzkFkMFYlrUSKcXRr+Bs62Eo3uxnjTNR4rUK3mUI9/b5mm2cCc1JH3TCYq4wKO/OqJndmGfo3UpJx7sf/dq2hjid4tk
    M0kG0S9CdmRBLha6W7LU10ayWTWwHc5iybLe6wdgHphivvz9Nwv9PbHAhztyWouXTYVyWQsIq9k+pMMqVowvJAMjDvyxXk
    AcIxusEamEPPL0ZXt8inh0jbRiFT7pUFY7rTuabMYpPiWVguOnb6h")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB37 orders0)
    (eval% Pages.write (rows samples planB37 orders0)) (by decide +kernel)

/-- `bin¹² × tri × shell² × bin⁴` with 1,314 instructions. -/
def planA78 : Layout :=
  ⟨19, 0x7ffff0000000000000d9000000000, false, layoutsA[78]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 456 2 (eval% numbers 1287 "
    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")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA78 orders1)
    (eval% Pages.write (rows samples planA78 orders1)) (by decide +kernel)

/-- `shell³ × bin¹⁵` with 1,050 instructions. -/
def planA39 : Layout :=
  ⟨18, 0xfff0000000000000000000000db, false, layoutsA[39]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 227 3 (eval% numbers 1137 "
    AKdSgGAmmq3pSrb+PCpz2ICqZtq0haPiFpVdXywBaCcK43oh67XCBqfDcmJBmNFaZGcBu94gx0/ArWO9Ooy+VqtmTVIRXa
    TnPCBCziZzQk1kyUDAsDKoS6xHpJihKhQZV3hcAa6KY5dT55ANm1VPl6uTCuV3dQbFDpjpk08/x7ExCUO6UH9TYv7L16zK
    RJjphA6GhpqY4CQdsySU76dOHRD8IBeQmdoVfNQuwgRXIt/tyMVN2YyU5n9I7eFg5+ZIO3iHbCyKaGTQm4Y0sEy4voIGMA
    GjfShrJSy5lbHHX6yTsvQMPq887xwKuHROPFDQxwUiVGAl1CXm8/3vQNWK8HFGC2WRXJIC1mbYqO1/NBffDL98iDP4Y9MO
    Hu5wQbvwLpQD3FxjZITel4ylpC6rLXr9DQtKtnalBsRrJ82mL8CMc/lLxtDL3gb9gJsJsfqmlQAGSKXaLt/ubWZ8W0s9o9
    M1iXiYQYinw+aqmj0H976mPohB/GrUgATCCIKVNXM9VtkgTtwlv62vlAhkmwH67YVOBdCOPVviiRUsxnr7n6ecC/kiqtt0
    D4AE4C1ee0JkRwHDZBhzhhNV6DUJWiH4e7smHZC7bYdQTfrcKCy+xSZ2dvCKyZ5CiCtNBPGdiBrXzQoKFUsHTuKX86q///
    kxSlFdDBC6LDK9C4OKqkMoB8qg0Uyi/J1lgULk/IeD4MS5ZXUgcTDCBKXKI72cvRj4X3VbOV7PeyuSMLHCuHEBVvzcM9gl
    FIn1ymehR+VLk3ueGukBCZHktrWAHsf1J1+CvvS/699/sU9WWOvsY7TW6ICMbAWeUTHVsjrxzME34u9WdwBTuOZMfKINJ9
    txFHaW3/9PxO9trvsZPr/kwfZsRgdoDICC8ldhcufQNEqAUi3GoucWnLv5QXsSlz9xTOx7G/m3LS9sH+Q43lvX4HnmPN2k
    UY1PMiTugeMyXmZZLDHBSx9UWQ9X5H4Efx8Dd+rtfI0lEQf18ls4QQWPzxQyf+D9Gg7FUafUFwiPU1wFTWzsL7EJP2C1xc
    cl+Ypw+gn3IJh+OQORjmLQoFh8SW991QwVJH/jxIPGVWCuwNG01Ez47YB+7axe+dhVvgxD810SIFG296JFWSBa8T3Ds5NW
    sYacbMNZOe18/MIsfTUoz9lA0xqcYN5+skSOjKRddbElcQF02mhxn1XEZ+IJwc1kyregS/x9HPRgu0hkY4lQHjKC3QFVfe
    G0va34xgcmQWg9TtLldDQB+obOXPXHAUsyxxeeK7G7S8jTTcUz+TkyAVmeHUk5iQ2AfpMp6j9KakRU12YHybgp3XsxZnoj
    CEGqz/doc+3FXfHdbmgnNsH8IvVcM7TPL/BpGNJC59e8G7r/6dwkBBco8Htj6rYQeCtnV+1l04SYSHjIrhkp53jAXdWWtU
    MjLJ3Eli554pYK2Fk5fy4uBUgvW1x/2A7sjBhhTrbPGa/ZX4d9nj7Gup7qbzU1s+44HkqJs1LdwtJ8cBh20ftYgw5Yp")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA39 orders2)
    (eval% Pages.write (rows samples planA39 orders2)) (by decide +kernel)

/-- `bin¹³ × tri × shell² × bin⁴` with 1,053 instructions. -/
def planB25 : Layout :=
  ⟨20, 0xfffff0000000000006c8000000000, false, layoutsB[25]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 348 2 (eval% numbers 1065 "
    AKBdCQvvP8yThc+4zIlPzQ9TJ5F4LW53tM2YpaSnjF97u3y3k7K7L3UdCREVk5O5t/rL/XLYut7fRXqNeKnl+CAdbgW6rx
    BZHbpxxII/iNPTN0cc5tcDLD2SOnMRXDZ3O7FEXJWIpyD4arOP389/g4PnvwUWJOB8PVQx9YGLplQf4fGNycHjNMupl/Pt
    iKhxZSGFHZOU9+s+EMcp1EcSze74EwSSEjKk6QSIm3TQEw+6sQA/3Ln/Ul22m+ZNEh0pPVz/VJ4+0J0Ki9fiRdj5bZ+zlR
    A4jO8uRA3CiPMO9MysDXWQKIp+KNTkSBl5u6pq5xnAz1X7wShUhLdKVCxuuQOKWE49Nb1QXJY4Svgfo3oNqAyd8HC2r02l
    lACacT+MKTcmjPkfTG9LjX2+U6OKN+LXgFiZu7hZGANrI0my5+DAxKwd0DOXhXJMUMElf0SD0mkPgAt4ArMMvoHyx6YGLg
    khlDqHP6ky2dSgW44RgP6FHIxwnwoEtCSUORGnG7wmKhKM45XbT0vlCXEjzBq0O4u97psVQr+Hwn3OH9Z/Qz4sSrWUHGy7
    1dIJjlWByTaoRV7eCgoU2uXJY44lrNVvAMAUUoKdJwLFSwIS/y5WxagpepvGWidaXQ+xMgZlpzCBd0AJR2FvAQgq4fr1uM
    8NEukPJT6bisFkLF5+s0CqEou1RQAo3pvP9Qy8n+Kl/0KP56bt80zhrq4YI9AZJez8NoOPlAv/H/LtVXTWQyp7LSFzWOnR
    QtH8fqDWBt8BaZ+9EWSXoY/dLEGjtLI/nJIBRNo2Aj5tgNdQ5UX2h9I1/6+9RDfHo7pj4W5H/vohnv89dJ1Hw9MpS0IfNq
    wzj0J/ctzh278/+6PnyZOiu3bHxQ2PJlv0tSxYQs4+k5W907ZpMhvPUT3mlhv6xj8aNSwURtYVlVtEDiuUQF1k3JfepxU0
    KQXYk1ouL+5ZAe+M53jNj+aPgNLHDZ+vBl8srd+e2kU3TljsTzv5I+PfT4MHU01NWw/bFyrSHEk/TKKVwDa3aLKcXa3i27
    lL7fTqPGss1GCEVOZpqe1zkfGLNPcD/t4hJTBcSPSYs6l4XH1+JZbcHNj1YRL7JmUwW9XUi01ixLLsFt6wkBdYqj777HxM
    Q9wfs/jnIwgHdMiIiNKncDIXjN/SMQ7vZvAnDgMKLciqqxspntn10qiW8lW6yVa2QxLE2vuAvRhdATHPMPkO0ke+ne3Ldv
    W1A3gjF/7B5QkePkp7Eoh/7rmtRE+eY2ILW5Z+R32Jo01mqp4eps8P2pkLRRjKvA1LQ9/5Nt26VFM1UVDdjCH9wiMgNmsB
    10aORZ+P1Ct6LB2V+WeFkmDcuG8WBfpcR+/9R/NhM3Q+IDNrWejLtazRLtNHU/xTalAZTnjCwlLKJ0I95+XNmvpUoU32XN
    Uv5g6s1Lv+0/5QEMvKBUILYfYJ54JmgBTCAuNORng3EDeJqL2/RsZ6ap0YjF6VCeewYi9QuczJEbKPLvv")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planB25 orders3)
    (eval% Pages.write (rows samples planB25 orders3)) (by decide +kernel)

/-- `shell² × bin⁹` with 218 instructions. -/
def planB13 : Layout :=
  ⟨11, 0x7ff00000000000000000000001b, false, layoutsB[13]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 52 2 (eval% numbers 213 "
    B0SEThjvSiQC0no/hk5ANI6ZIXqEFeNZ32XhJlbyjuqwHOyGpeY4lOPSDaHEQfDEeKqvEzHZSLh/ZoAbb/aCIP+EeDec2Y
    Ly52WKYARmnz1w32mAu/gb5yi8PJS28mftFakFsq5B2+m3EhUTK/0gUerauh2sEVLEnfUojOKvDbuTuveC28BH03adm9/I
    fLtR2V56jgtAVBqAsVfLEPwRnNcdOtLtkiCV+l8M0Pr1fsLUk5Hh4Dv8nYuSMlxlL02OHV9JNaNOkrkyV+lm2FENp8ovp8
    i")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planB13 orders4)
    (eval% Pages.write (rows samples planB13 orders4)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA06.total.add (sum0.add sum1)).add (sum2.add (sum3.add sum4)))

end PartA07
end Shannon.Flower.Wide.Certificate
