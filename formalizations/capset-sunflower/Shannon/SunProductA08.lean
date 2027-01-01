module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA07
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA07

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A08 -/

namespace PartA08

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁵` with 2,709 instructions. -/
def planB8 : Layout :=
  ⟨31, 0x7fffffff000010000649000000000000, false, layoutsB[8]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 829 1 (eval% numbers 1029 "
    AYScPFEPn3//dyw+QyWF5S/dvjby2NXhrCkp7ALW7KKvGJ10LrmQrBgv966LWUkHMaKjxcW/SNDkAJQ61oAuiW7g6TfF2K
    folazRrr1M+U4tIMoKdbiXCm5HltO/jdRwfVTpyMAEN7Q4SLoLsLBJ0du8lv7QA2xlFHmepsn18srLeBvuBrAcEayTqyZ3
    8q7KyYoQ9x/8RYYAmM9UPBPGDKI+y7ZDn7N0sDsDQ8fWDhsGOdj0YEsHMsZx7UCx+Ie02MLjTnPBWsnZiyFcVvsdfXSv41
    cZ7qc44KQoiI49KAiFgSixR+yTTHY6H+vv/ol/KmRea+oeW/zrZzIaI9qjrnSQG4QHTVi03FQ/t+IZFy1v13eIRVBHRhSd
    kx8cRc2uuCZO5NC4BHC2+TV1dkKl007gHgJYneYsB18DR1P+8Gn42P58qYqZYbh1tUdufyhCSfhKA8lO1Kt+DU1mGTNFr7
    YbZzBteo/Paady7zLLjUTkZvWN0Sd8+fJkqQVpRNF3GKM/5IUZQYeVijYnqsqCBHTY+lvSSHVhj1mN0JJpdxGMK1WGcxXu
    94gu88c10ePXdNxoVs3IZds0nbXMoixbzLqjcBA4jug6szHySfWEM20JREtXbIPA1NugY4PYmozGkZ2ufGA4tuM7K2muYE
    LFVWeCzjRXGwVYaJxoUFMLaZBYpBr9MF9UC8PcjiwyXJxn37HLb2BtwIf7n+q7j97pLdkJHTGMaIf/DvI3/Tce1J03xLGr
    wcrv7NaDaFswb3Y9OkGk4ys+qN5DINNyT2nNlu+jQzQtdK1tKgwF0b29TAQeLBS2WJAz6z2It55DDk+RkVSHzReICGLWs0
    yFW6n4wyhkEat4cAMLztEh97l10QADEHCL0qioUh8DGf5Pk6Mv3BCf68zruYNmk3jeDUgRNB5NdH2/yNnGy1yWQP8NJnrR
    eGxAF3JLH9tfHNSCOfN8hJJsCUK/Lz7KsM9/EpUGtAQZq/ErOAHgonO7qbDdhmaK0T8ax6ofcsMqlHpN7t4EwOf1RMTde6
    nMXFqOJ1ml1+y7OvT5W6hbTiUqBAypiKa9uzmsS8u8O0Bd8kyJdAQaydwxhJ/GdpXohmdqmP9aXqEn40CZOrqgs/1FNysg
    rgs0+q8HU9lsxM/g0IV1wwH+p5fNr0bAdDEZoQqF3smgTQQ3gVvX26ljtxGy62kDKSG8HXZaNLQEHG7CWyCJQUBL3rGEnQ
    mfxExWbSVQe1G43utLycF9W+qcK5JFYng+6QvH5pmwwyRkdTUj0ONxCfy3hTwvrSzQJisprckwHsFlg0/47pQdnr4rQHLh
    P0NEBau2U8fNrJzsnkSuHPcU3aW78R/6TsHj5ozCFEo3bZafxf2sPhshEvz7LE040nOnziwJdgK+TMBVNFLS65fehJSXGp
    b8SfbdG7greHEyPiXRzZXF5DAEtf36bfOKUa/K7i/TV2LiMuVTk3VcEoCeYdq/nvARtvyIlpIUrkBy9qpcKbvLOTpD05Pp
    5alBSVudZ9eygNIzYQrtwhDIT/XnKgvihsKZT7yTHBbGMko1d6ekh")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB8 orders0)
    (eval% Pages.write (rows samples planB8 orders0)) (by decide +kernel)

def orders1 : List Row :=
  readRows 829 1 (eval% numbers 1043 "
    AD6XJUqmGoJod6ICY5sHgazrN3PJTJmjQ6DJlQFf+ZeX5TVS/QGy6TiGi15Ir/jCiiWttBfVNAvxS8z/D3/FRA9wu6/DP1
    s7FMuPJX3PietIEpaQOUnBHLD+DCdu7q1lDNqbANCJx8M4oGzZHKwWotbjgrTO5FoEHRqQio4Mpi7hrdM+gaurD0Emmotj
    RdemrgzH0zT0J+rwEvNYI0j8enevnd7g3TJ/EMMqG34OX7Vf6VRphCsje3LEBJ9PK/SHlDy8Sptm+3EUZ0sw8G2NMWTlAp
    xShWmVXc/YX7X3rpT1dJwYMyRdO+xqI899grstVSV1aavJAWr/9lMkdiW70XFZrPcEvPdA1UWmPaMX5MXmhfrPDf2Rsw04
    I7dQsBQ4L6mK3J4eBssHageb5XIg031IerhjP0XdcB83bMa96EkP4zgW+I/G10a9dsPCi+zPMHlihPvHp9y8ghXM2BbJTW
    uw+ftOY9fgBrVgNScAQSrvX3IcAh7HQ/Cdoub4bGiz98A9Z5w3vNe2cA+xoW4N8WJ1i/Fi28+cNlSTrH/wNnBZ1jmCS1qr
    olfkGVk/MEy1OE1/cOodDcXpOItO6QLxd4iOTHI598Y6nfDyE7wY7SImkEEnygSa6D6jNXIbHomgLHM9i281gcPoHmjTpj
    V8NP5JHMxU9PRsxyL3bN+M0KhHi+j/pwry22EPs1eA254zvOHXRwm34V9URfjLDSkaAg73NScWfxSWOgHVl2IE+tUp3QbD
    UVID1DjBFx2vW10mp8vnr77o9D2PtUn9kd8cjVmMLBaZGEkXg8Oz6XlKcH19XYTuFU1LQtseWLugHHZ23H0EyPk4tuZLz5
    Eh28HZXYAXG6N7juOOfzwaLDjA07esFui7cOUn8lGVebUKCJJ1U4vVkf1MOW9tUj+V/BOqaBN8Dm5Y8doPqrReP1PhK5M6
    ucQZvBENhQSNkPg/He8IaErWC1w9lKvuxGhhiB/1S5W+CRdhRaNJ65+ro3y/eeoeVvyhK/ezmcwMHvf55ESp8Nneat70WR
    gNFwHe7hB90E+SaiVUTdO8Y1VBhvZ2+HBwA9dIkorlWtYhcopUm6cDkAHCzzaT5qijZF1cgHgH6kaRk6KHlUUIb8Q7MR7g
    VbMAYtmc6/RHFLcH0Pu/QNcWizTCp08bgSk7T+sNOJgd/bP/3gM585pL09HG9x4BCHNBQQLqTIlCgbP9+E8DREst1QVhT/
    abXoJ1miJ2bNd5OyYBbvD71Ykr0U65h2lWqKV48AC8LJp3H5/OW4uMD2+0bmFM8yNMB/qq81+W5dshKyzY5eqihM1tZcox
    EuN27Dx0IoPKsNVSM4Ju87fNCcnRA+Rm1egjbOn659GGFyaCd8Vd1Aapz2sA4PpwsqI0wphg4QBieWu1EKi9dfPo5xkzGL
    PCrVq2XdpahDOz98TakYpFyowxHEpKBHNmaRKeyPTfoDBzJNLkcLHWmyAJFCEbRbF3aJpOu54c+cqmrGTlzexVeOHzDLmO
    lCJ/OyRGkmGKVOnCHrfBNvwfos44xWJqcOiwsYYKsdH7FyA7b4uawbnGhsqpqmnAoUAYRnk")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB8 orders1)
    (eval% Pages.write (rows samples planB8 orders1)) (by decide +kernel)

/-- `bin⁷ × shell² × bin² × shell × bin⁷ × corner` with 1,809 instructions. -/
def planA60 : Layout :=
  ⟨20, 0xfffff000000000400000603600000, false, layoutsA[60]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 564 2 (eval% numbers 1545 "
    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
    I")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA60 orders2)
    (eval% Pages.write (rows samples planA60 orders2)) (by decide +kernel)

def orders3 : List Row :=
  readRows 564 2 (eval% numbers 1441 "
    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")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA60 orders3)
    (eval% Pages.write (rows samples planA60 orders3)) (by decide +kernel)

/-- `corner × bin³` with 42 instructions. -/
def planA51 : Layout :=
  ⟨4, 0xf000000000000000000000002, false, layoutsA[51]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 16 1 (eval% numbers 32 "
    CUGOA41ay7XRJqNl5F4CE7/ATS5lGaRgAYk8VrwY1jsNuoUKMccwgsh")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA51 orders4)
    (eval% Pages.write (rows samples planA51 orders4)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA07.total.add (sum0.add sum1)).add (sum2.add (sum3.add sum4)))

end PartA08
end Shannon.Flower.Wide.Certificate
