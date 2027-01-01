module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA03
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA03

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A04 -/

namespace PartA04

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁵` with 3,801 instructions. -/
def planB11 : Layout :=
  ⟨31, 0x7fffffff000010000649000000000000, false, layoutsB[11]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1146 1 (eval% numbers 1436 "
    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")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB11 orders0)
    (eval% Pages.write (rows samples planB11 orders0)) (by decide +kernel)

def orders1 : List Row :=
  readRows 1146 1 (eval% numbers 1457 "
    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")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB11 orders1)
    (eval% Pages.write (rows samples planB11 orders1)) (by decide +kernel)

/-- `bin¹⁶ × tri × shell² × bin⁴` with 1,512 instructions. -/
def planB23 : Layout :=
  ⟨23, 0x7fffff0000000000d9000000000000, false, layoutsB[23]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 502 2 (eval% numbers 974 "
    ABlZQjJsh0Zm/oTKfOJ+S9dK2cXOhMN74Fbi+FQGcMDiTjOLroWIdsccy++KI6YRNXYxR8Uw/4xObKw1CghVv5nkLvJURA
    AO4WSt6mOgEEMF/5vnnK/SmQb6hd1ImUJbMaG0oDwMV03MY+J3hQtMCPFSEDw74jB3t+dpuIrmAsHIIroNwTRjqVzXEvWA
    ACAFKfCqt9NDC3PRAcGFvnxYz2VuFVK0CLcIZsN7g72SZtW5w55ti9r3a9mOHh09eT77KZecHxqFI7GhEFAK6yG7R2Mmcf
    tI8XzwOv9UpqRFF5ejR8bRkVhBOGPh/IpTB2MZODLv5rPXj2220h25GEs3e8z5uekUE3IQtOj7J/t6OoiGxQHhY7/mIBFO
    kxN/U8dY20ekKmb5k+JlpToGG9aV3SFtV1TBlaXVMZaVAMfsiHUz2GHXiRAfpXwiUCJmSnJ8MWazHf+6vlz/shD1H3WzAM
    8MONpxWnUdYJ37XDOyQymWsD9tWJBxN9j2CTh86Pkd/YDAiCYX/LCVttsyMDJMo24Kyy2snOg+DZ09xRADs2FuCEEif5Lz
    76If4SujozaDR1f2suPRatV3jYC0hFItDsVFbZOA7lLkn32/auJlei2rOIIhT51eLG8ElBkAB5QaX/joBlogbBbJ5lr3rx
    zSGa5dFgpkgvyJG2lK8vFI1JZ3j7Y/nNoi5qE3rIdRk2uEd+IQhBQEnpxjPYJj+ifYpHvozEKRrBAaHgi5Zx6iiFTLKLKf
    seZUbq5H1LoF5GcT2T6SOxJXJ9PiYQ94EWYcwVvLMuvPrRqAGIFNvMy9iCA8xye/gzon2hKCe0WZj7bTaM7YJlfknlVA7J
    juBFC6BetdUcX7Fho9R3d7qceTAJ6/rCIaNUqVdCyZ653mO6Y9sn0G2J4ov66i1sMb7kWWTHV76LZ4rFVCm/zHXNAEmmm9
    aNX/DYgx3Gvnq1KbmtFs8+1C/Hj1hC/svWfZPyANVk1Vx8j1f4a7gJQCvc1Ijdqc9JnWbBdAbvCt1336ny1NB6Ph1/rv5W
    13UsZ1Oe2r265e0cw/9sGkIzYOny8I+3d8/nshPwcdorfMZAC/tEbPXXSd7HrZP6p9gARRTH4Ev/r8i0PTv0ZzKgeDpliA
    S2F2VnxC74jhmvh5k78EulryNQpQ+55Jydc5c7oStzaw8zgRvci0FPgFq93KzZcQbzX9d/MVrvSCYZnKjQ5HcGw+DtRwRL
    ttp07Cejc74UERQZN8MSJrxBrj22amQ1RAC9F1AJX/+vPMe649HqFMV6ZS1nlT0Wk00ExrDv/6UBfuJdYOIF18agXj4ycs
    pGHREPhSXyW1aivyDkRmH85HD9gOWtQwon7mx5aJAxZBx+kMY8Vvp2x9puOArWa9z9lJH8+OS4aHU4M8OjgQxRU7QhpBkg
    pf43gvpyFWssaJLq3Nps9oHXahG+XSkjwz53JiuiFvgVpGx+SISLRX4AeUmHuzwwghVyWFtShcX2HTPATnWszhgyc7plcg
    wmqFsoib7q9pgkg5cwKfy0wRXf0McoFaJL6iZ5TFTDpnO")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planB23 orders2)
    (eval% Pages.write (rows samples planB23 orders2)) (by decide +kernel)

def orders3 : List Row :=
  readRows 502 1 (eval% numbers 601 "
    ASGdZUjOo9znSaZ9ecEwcOaXuUHk0nLzyv6IHs8zqMlW9jqleUgOjAD8DX0/FijORSeudhGNto2QwQLYhXxH+oAmXTBVr/
    Fk9/kNQAW03sOm10jDhzpC9JxBAFQLDBt39hyE3yT+NZtX2VRdLqIBGpLIixzLMmXDzT+8U60xwOlWN9yWN4kNaBLQBK1e
    pLZgtXhr2sJSGX0rqRaEnc5OU6wb4PlT4HVwpfGInufu3K+XRPU9VgEUgH7tuJjcKvVJD1ubQLhQhTYhpOGTQa44SQ7813
    +9KFdfRyp9YNyzkxXAHdLlPKh4xDH9HvxKePuK1j3ADEJqQvPMm0S1RHgr2ODqOs1Lqar8ya97V4vtzVNnGYViQgnd1/5V
    3IuMmj02slsfd4s2YU+iv8t2jSqhRj/xXEVejDebuKrv0mglZ87g5eCISFSy6YOLODYpLNm6Pc4AR4awxYDIZAvD42i50S
    l8LXBgA1Vn8IaOhH1cwKDfzIeMYLoAyZHsboznKSf5/Qxgen/Uhck9EC9Wiy034YNGeoQmf6bN5Dyw9B5GXv/LtaFX4Ywn
    D6mbb59cKiHo96d28kefuFPrTQkj3ESj+CaIVfHSd4FerO8Bn08N/HKT7ooIQc5En8P+ai9s9dg3tF7zIbFGqlmf78yL4a
    WBWYOmoe6uR9xcY0WR0H8SRGOx6k82jvigawnCmJuBbsIuCQSgcTyVaaZ+bZ39Ho0mEoHj+qd1DSOlDrWIylNI6mpfkXmW
    SCiqi6R/V3s7ylQdoIu/+jze+FERfrgU1ES/e5eK9DuPM9mR+8iIOjbLAiBNy7rGRIHj+xYdRHrCQ52B/ssUQ3kyuG197k
    RjPKGASpw7ubNG17n5W4OIz8YLE0GA35TZ53+SMmImM2zbs")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planB23 orders3)
    (eval% Pages.write (rows samples planB23 orders3)) (by decide +kernel)

/-- `corner × bin⁷` with 83 instructions. -/
def planA24 : Layout :=
  ⟨8, 0xf000000000000000000000002, false, layoutsA[24]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 20 1 (eval% numbers 61 "
    FAMcLMsNBFTfQYD4tXNtoey8lSxFgAjAfctFjTlOerkdgZmIsPqJYMJ1tVDgAY0cILQbrcRO9rTQ335OoR3J2")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA24 orders4)
    (eval% Pages.write (rows samples planA24 orders4)) (by decide +kernel)

/-- `tri` with 4 instructions. -/
def planA15 : Layout :=
  ⟨1, 0x1000000000000000000000001, false, layoutsA[15]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 1 2 (eval% numbers 26 "
    AFCdQdtVn+0KC3sJiQ6JeW0NcAS5kmMjOhM3zB3")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA15 orders5)
    (eval% Pages.write (rows samples planA15 orders5)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA03.total.add (sum0.add sum1)).add ((sum2.add sum3).add (sum4.add sum5)))

end PartA04
end Shannon.Flower.Wide.Certificate
