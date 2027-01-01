module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA16
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA16

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A17 -/

namespace PartA17

/-- `corner × bin¹⁶ × tri × shell² × bin⁴` with 1,000 instructions. -/
def planB4 : Layout :=
  ⟨24, 0xffffff0000000006c8000000000002, false, layoutsB[4]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 298 1 (eval% numbers 662 "
    FWHAFFf+mz+0Qlgh+guZN46B6wG0KBB6wA8aoEOJ9RYBixLVxQJtDbNXb/oGRZg6urlRTFhI6iwHc52TRC9Bk88SU8WY/t
    brlAfducPcVefftDnivEHpcWyYCZMUz81A2JFeM7oNUolHoEVJzZ0OZF8dS1AqCdNi+NEDfjX4OpuZ8nF2GiDLltgM+fFi
    RCBMJiHDRdxndt/ekpcr2tj8hzzi7Gj8SfDqujfeCuAHx62ba3J6F0ih/a0dsF2pta/Pd27zsRN8ti45H/oDbmnp8/WHmK
    /MvmJovQs7YKKrNOMmro1Jvj/oe6DRKXoM38t7gU+ukmHV/5ZPG0uNev5HxoR7pcYqUiQO/aWXsKG3VhXxFTfSRp65sWvi
    74DUWl1zv0ivXgyelsYAdw2e3eHG9L0I8yVinC/+HT4fbnyv0RruNfqHIcfdBf2xYAB6w+h+WCnTs5PGqkhmCXGuRL77z8
    cHNzwl5QxucWxqUATdUqvajXG93b0j8qrcqviSuzIRjgQxmHAl9Uq+dtqWofSKnJ9NF5OiVY08+zuw+ylUoWi6pEXM6DKI
    6J7736i+IxsATL482WAunSAmd+1A84OBYUdYLiyH+d/4atD1Ntlna+8nuU4I8ejZ5s/+07QbQzUkfJkHr//CMkQEBePMeL
    5dhrbO1De+nWsV/j9LMb5zpDwgjyA8xJggO2KmIdctsj2EYAYyz/p5gPHZwzLvrCg6kXJ+xE/AquDIeQuehUvTskrvZJOX
    xt0WdAXq309GlsaRYXqSteDFV")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB4 orders0)
    (eval% Pages.write (rows samples planB4 orders0)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA19 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[19]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 132 1 (eval% numbers 166 "
    CAWRSD7OSN7tl7eLoTEFAvZGw7DpmGDDqfptSv9fFRmT14HBlonBac7e2gGrEBgd/yxCAdhrLG1WD9tN2KGUdBK0bmfxlg
    boGc7Ziv6FxFej02TQCKI/sHs7X8fKptBDLqloMOAu9cYCUvflZh3bXYQwIMVzbFHH9HUrhwQYAB6BVhB7Mzf+5uqOnfqB
    3lgwi04jldJwdQfR+BuHdxyHzuXXwh+PTZy3vGbG7")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA19 orders1)
    (eval% Pages.write (rows samples planA19 orders1)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA10 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[10]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 132 1 (eval% numbers 155 "
    PIWTTg3S+31qlNdVeRNexmIrjWn8q2FaNicDvdWfh+OvdWgclNDyJfqrvVRsnYAajvnN3OFQYNZp7R9KzPhSXd1rH6LJtN
    FO7PvLoW5FtKtRVDJjlwR17oRtCBw/Ne9ZYge6Dpyw3UyVTtzBfu2Bn8In84nzA7UhwVWswrogUGAepzXzWcMwwd/gm+Hb
    HOBVsFfZZTmULiW40gOn5rXqX65sVx97RU/TS")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA10 orders2)
    (eval% Pages.write (rows samples planA10 orders2)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA11 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[11]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 132 1 (eval% numbers 153 "
    ADeGBGqtGebNcGgaG3I6RIe96uoZ4JhxgslnFdXuULm52jVzBAtgam6lqoVR6/LIwTYXj5V7fCznPW9JaCeZ1f5X2mmx1L
    0JtUvoQybVJPDE8W8b9jr2y9B7nc4Dd/OHo37NadLDSZVs7T0GfwhIG99cXgBngDrDpwwMAOaAx1av8GgKpjpc9BbBkGEu
    tHyKD67Hz7PCx2ZV6sGL/sAsSvJQ1")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA11 orders3)
    (eval% Pages.write (rows samples planA11 orders3)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA7 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[7]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 132 1 (eval% numbers 150 "
    NAWd3pQUbrVo2Qr4xiJjIndNJspLNDYkE3R5utyJH4JhjbQWbRs5cMX5poD8QYAT+nAz+2adlr7ehh8f63aVRvrRJ9rX+A
    IgdClS8o3twUAXRSLykrKTJqqFKaUvtgTyQB+NulsDawLImuymQaUGD1TVmLbBF1VAbnwAA+YLVDYFD74Fi4EFa8HcyLC+
    9DDjTCb/Nbxdg/RhYpnjqDh389P7rEy")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA7 orders4)
    (eval% Pages.write (rows samples planA7 orders4)) (by decide +kernel)

/-- `tri × bin¹¹ × corner` with 309 instructions. -/
def planA29 : Layout :=
  ⟨13, 0x1ff000000000000002000000001, false, layoutsA[29]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 62 3 (eval% numbers 409 "
    AAVYKjTFM6koGecFA+QtU4U6nFIIL27+EymSX8SFqGK4HP2VLwxHXiERpi2wsBogARiHCWZSYDFFX5iStWKKqpyiugXuW0
    KQ33dxLso0xSEdvQ+Yhv3YWf9Gw3c5J8VMJLzo7MmdsLETmWNnUACRQFfqRR4TbExzmQ678DLjnxMluAtKj4WzOGyyTkxD
    yzpazKYEY0KoCK8SobzkErotnxr/ZnXlpPqWfiV85iE2InOhd2dT4aZ6IyN9Y7253NyDewpCd9CtAhwPUb/Q+3y76nSg4k
    eNtw7pVeCkzJJ/B03j8G433hxnqyUzb5RI924Ye5m2drBhXUmRHpac5Ytwd/Y7GOcdfxcI5CdorBK+mf/bl47UE4P8nSik
    LuVQFi4UOiBF/qcnoXhRWu3TK6w4E9tW2c0axG0A0bhhOqlsg1NUyPOzj/MG6DuP1+O6nG66jWGQah+bxi3s/PbsUmpH2+
    1nJ/0zCBJTiDyIkLqW84HZB4ft4/syJw25HMyP72a94iv5Ges49TjuqtLEX")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA29 orders5)
    (eval% Pages.write (rows samples planA29 orders5)) (by decide +kernel)

/-- `corner × bin³` with 37 instructions. -/
def planA58 : Layout :=
  ⟨4, 0xf000000000000000000000002, false, layoutsA[58]!, by decide +kernel⟩

def orders6 : List Row :=
  readRows 15 1 (eval% numbers 40 "
    DgHAxQBI04mJfzxYtKZ4IHcEeyNPodP2aMcY2fQPZI087RQeFfTklB1D4oOcL08t1JY")

def sum6 : Subtotal samples :=
  subtotal (rows_ok samples planA58 orders6)
    (eval% Pages.write (rows samples planA58 orders6)) (by decide +kernel)

def total : Subtotal samples :=
  (((PartA16.total.add sum0).add (sum1.add sum2)).add ((sum3.add sum4).add (sum5.add sum6)))

end PartA17
end Shannon.Flower.Wide.Certificate
