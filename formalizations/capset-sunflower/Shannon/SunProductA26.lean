module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA25
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA25

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A26 -/

namespace PartA26

/-- `tri × bin¹¹ × corner` with 286 instructions. -/
def planA64 : Layout :=
  ⟨13, 0x1fff000000000000002000000001, false, layoutsA[64]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 62 1 (eval% numbers 184 "
    ABZXCtvbfOrMLGK8xyMwE/DwBHSTjW/onM/PbgN3jMLfzpv6T3VZAv1bPAIy0NwLaqXcDWgCAq+mhdPGAOpBSG1ZbBQFld
    37vrx8f2y4DMuIsqDMOakGSfkWiw4G1XgxiUWWpNWCtvcIAMQmCYaucB8k7vqvU4aRGHaMPtBDmZOZEXyhNryoP5CbDbeT
    6PdScpqlrBUROKBjAFsCEHWYG")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planA64 orders0)
    (eval% Pages.write (rows samples planA64 orders0)) (by decide +kernel)

/-- `shell² × bin⁹` with 217 instructions. -/
def planB1 : Layout :=
  ⟨11, 0x7ff00000000000000000000001b, false, layoutsB[1]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 57 2 (eval% numbers 218 "
    B0SFeRoBtouOkb6+AeCwXDCbTnZFE29xA3drynw7Zfz55bkS5Te3W+vBh5+SgYim+i9FB6IElps3mM9sHDVx2jYV4LJoY6
    eTAHbZp6YHwlU9Fo8q74zyQN8SWIN5zw/gX6rGXSlzumpCX/pZDkv/5n/uH3xMpD28/rKx8GhRUlN7YdE8GI1sq4k2ZmDs
    bFA2mWYzc2KWlFp8VX5NAiK/IkNEAVc7QovL9K0FjlN1IyQ4I6EYFOLNEGm3wpzU0nE7sagYL7svXzYQRoznIQNfrKIbts
    W6TE7ky8yRL")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB1 orders1)
    (eval% Pages.write (rows samples planB1 orders1)) (by decide +kernel)

/-- `shell² × bin⁹` with 254 instructions. -/
def planB15 : Layout :=
  ⟨11, 0x7ff00000000000000000000001b, false, layoutsB[15]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 63 1 (eval% numbers 145 "
    A4SN8dTv04RGtXtBf4APdJQFT4Dc3uoKZ6CCDBbNyC1i69/cuvGxJMi+UQQZRoGx/O4GIm9w7Br6/otcUdZfmaOdbLpPMW
    RRWbCX5TcbMcSEoGVu5CvXdFHnjAwtg/RZWtcuzQGlHl6lsV80XqsX9a4eQ7NPNueoyRe8QmFl84qneFxZSbjNOkUG0/Io
    caCt1DW")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planB15 orders2)
    (eval% Pages.write (rows samples planB15 orders2)) (by decide +kernel)

/-- `shell² × bin¹⁰` with 239 instructions. -/
def planB17 : Layout :=
  ⟨12, 0xfff00000000000000000000001b, false, layoutsB[17]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 55 1 (eval% numbers 147 "
    AgUdXDHdmSXwRLnINe/UarVc2wPAkjxN5lvBIfxoltJjcTbmZCwGDUAMjRbtlrwuFVxNunEJvbCBGYm6AL3PFE1p9B/WLE
    Zpy4Y1yVImVruBg6gbbi4CHOKVvq6caHTF9x4zbvMOKt/Q9xt9guGTtP3OGfViWb6UY9snBlgK/EUDVUrVqzOfmMK0HbTK
    5Uh")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planB17 orders3)
    (eval% Pages.write (rows samples planB17 orders3)) (by decide +kernel)

/-- `shell² × bin⁸` with 234 instructions. -/
def planB2 : Layout :=
  ⟨10, 0x3ff00000000000000000000001b, false, layoutsB[2]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 63 1 (eval% numbers 144 "
    A6QKQXkACNoOb7NLqvRTLIrK2m4S7tWbsN5zI6MsE349fyQgBBaZhndwALQUQgYKCGBfdba9ik/wV0uvENM/FRHpGjBYl7
    btX677LKwJDgoAxBX9n+oHj1lrxG6JEWf5LQUzhG950HR7rTxj2d+me/MKITIhB2zMXM0HQx7Q996AjbfE5LCJoUvAyV15
    pMRG7Qv52Cvpa")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planB2 orders4)
    (eval% Pages.write (rows samples planB2 orders4)) (by decide +kernel)

/-- `shell² × bin⁸` with 198 instructions. -/
def planA73 : Layout :=
  ⟨10, 0x3ff00000000000000000000001b, false, layoutsA[73]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 52 1 (eval% numbers 144 "
    AAScIIu6EpBxC1jcmn3MeE1AcVQYiC0an+iBGK8h8cbKRo/hRKNy7V4Lxya+5SdgW1nsg9vMY+oO/+oboZnC9eC4dOY3cy
    vCzHBxqNkHURYoKcmagp4PGwEjodQP1bTsWAtVMYYqI5Ihc/Bc8zbc8eW4WeDoV8lrsQm6M/uO5IGnwWu59Em6E81IV")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA73 orders5)
    (eval% Pages.write (rows samples planA73 orders5)) (by decide +kernel)

/-- `shell² × bin⁸` with 179 instructions. -/
def planB30 : Layout :=
  ⟨10, 0x3ff00000000000000000000001b, false, layoutsB[30]!, by decide +kernel⟩

def orders6 : List Row :=
  readRows 38 1 (eval% numbers 129 "
    AeQRODwrRfwV0Z8fYhq+rOembFORbLLOJCjIuGmUW2Zf4qruYMvp3tjKIQX+zo/kcap+pcFbzSA1tZiiBCUboThzT0blqB
    +conKSg++lUAAH9HoRcmjM1kybKWZCQs0Vz6upGPfiSmz4lYl+BZngNvG")

def sum6 : Subtotal samples :=
  subtotal (rows_ok samples planB30 orders6)
    (eval% Pages.write (rows samples planB30 orders6)) (by decide +kernel)

/-- `tri × bin⁸` with 123 instructions. -/
def planA36 : Layout :=
  ⟨9, 0x1ff000000000000000000000001, true, layoutsA[36]!, by decide +kernel⟩

def orders7 : List Row :=
  readRows 35 1 (eval% numbers 104 "
    AFFboOThIiQLbQdXgJjGcdNueLYRhRiAXDnDzO/kP4/IAeFKk7Sqv3ZuzHwfboKIg9mAwa1Md2yZg/8HlkU/UUhJXUQFCI
    B7ZHKDDEjgF0yD+oYRlJLWt8zBR")

def sum7 : Subtotal samples :=
  subtotal (rows_ok samples planA36 orders7)
    (eval% Pages.write (rows samples planA36 orders7)) (by decide +kernel)

def total : Subtotal samples :=
  (((PartA25.total.add sum0).add (sum1.add sum2)).add
    ((sum3.add sum4).add (sum5.add (sum6.add sum7))))

end PartA26
end Shannon.Flower.Wide.Certificate
