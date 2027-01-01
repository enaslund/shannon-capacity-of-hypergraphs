module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA13
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA13

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A14 -/

namespace PartA14

/-- `bin¹⁶ × tri³ × shell × bin⁵` with 3,639 instructions. -/
def planB19 : Layout :=
  ⟨25, 0x1ffffff000000000649000000000000, false, layoutsB[19]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1123 1 (eval% numbers 1413 "
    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")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB19 orders0)
    (eval% Pages.write (rows samples planB19 orders0)) (by decide +kernel)

/-- `shell³ × bin¹³` with 916 instructions. -/
def planB26 : Layout :=
  ⟨16, 0xffff0000000000000000000000db, false, layoutsB[26]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 270 4 (eval% numbers 1277 "
    CUaK5Yh3HNwLirofW0dC000RsQ11+GbusrUYbFwMyhOfUIcHbex0438M9R3OWAgw9C9If/7QW2WQG3bjwbqqsurNG/monq
    VXnZH4U6JKr88/cbwad8CIYA2PEilXDrij1xXo7pBctOQM/cpE9G3a85VBL55SlfD4WmAB9Wo0l/ckv5OxgMA36RZ8eHAU
    7zcAcdel93IA77FCHOzzj7jxBHsW9L+ShEG9NVzTPyBSp1hBBAymQC1dQEUuk6SfPJ0TsEUbwhl43ve2/NO/VoxiDeugfE
    6ya5mQpQzaKGTLPzGJNmivTBb5xAI+pWsWHPYLg7jskRzOFelytb5PiBuO+h8fIhn3a+FHm3kEcIrFZ4iBbOEYFVT7s8GS
    PbI4Zv70dHT7rWH7jKKU2pwH8qh12sdoV/MeF9xmfA5kVxe3+emn90DkPpP+GHCTQxVhi48/DYgfwuCTPE7kgXO7aHs4je
    jd7Vr2jIi6NBX1dIY7k+z3DbkwC+uamyOQHDOGQrdGxAHDhlKPoLI/9vra6sE7C+mx4ifpJuPEeRffZ/ufa/+D4IksCZEi
    rMg1iLraQT63O1HEkEyz14twug6ZHQ0GMdxYnGJlULc0mFlwJajw8dfc27ZDFAQGdwpw9r/+JOlaSjky5rwxDY3lnv3ppf
    kY+qoMu23yMtH6n/n1hwN+tIEpUW/ab9C1g++2MnnH1vSgvFCaKZcvO+pvUQeUDL5dOq27Cyxy5itBI8MkxM0Nd4hL2Os9
    3VqQd8LHtXC0OGl/4P4pMM0FgHO27Fs4d8RoNUgw0WchNjz8F4WAdd7otuKuSa5t8uyOQ77WHu52ze1iFISxkA9IFdzez9
    /bqtXaNBggC1CiPv/mx/vGWGLV8MSDeIGjwKOMCsTaDHHloxfu9Iq03oYoXY3F6zA+B4VtQMLNCJHwtZ7QVeyCMBsRVIzj
    bf/RNLXRrs746L2zrJ4D66yAhnzzH9uBU7iW6tjWtd6tD3V8Ssfoo6GrtgBo2iYJ2x/PbOUhfGQd9jGc0mSxCS5wyYmu5j
    43c4mP4BszTtxctvij6wt2DE/ZYMXD/l2ff0mjGET7VAEWF1m9RkGiH9RxDoH5VMJrg34Y5CNp/G9VSBD9wNeY/YRO27wo
    y06DQOOG8PnefCSCNzlpN3BCAjmZfyR8YuTNFJ7tr5AHvyQ/gRDIRLXZ9tFHcyC1HcRNu+C4ZGNZlE/QcCXUCo011X01Nu
    AmWo7OAa2ExrGo+eFmrifXUKBE7u0NOIu3waEd2YlBmxrL6ZFghPo1U1iUWhbTATbf1JMWKDgdqzcOg/7wQclvSi4kXTJ4
    UnqLxkerCKB3BW9o6gy32ws+K1V1IzxNdEIsak3x1e94dTaJVfyCpL43kAfAmhiB44GSkM43U0VsW1igP737oFsClT3B4T
    qbTvwm9tjmtYbNUBE+aj78yLpT9P7UAICNNoeOF29uc8munggZdTA8+pizY5dwPETZx2e5N+r8HAeI9f28bDPdFmlb0db3
    3/5yR402iXUkhs30751NgN12EjLtk/5LakQ4gShD9HlshCSnXNKYOq5yfwyQ9BEMLAEAsXaaWoimhoL8wHdW+sqnFfflt5
    5gtHxmmlIcoTcyPp5WzTSYj/PsfE7Svc0pC2tu6bEPQEgpXA5fVC9yW+YxxAHIGMHfLn8nHjQaCGHhonjjA8WsDV/f5wAB
    WrBuRxaLGFgdKY5zQr9zIneQY0T4GkbV+QNQQMT7iAJ1RQ/X91ZNY8hvHrY79qdsa0TGSDjLzgvJ4QtofP73MFKr2Wcutd
    LldAS6hn/8hSv1qjA0b4TzUy1BoAbnoQvzZzcOFEkBF+dyGS7Ly2VIn8M1VEfWpM0j6CMAK9uuA8B")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB26 orders1)
    (eval% Pages.write (rows samples planB26 orders1)) (by decide +kernel)

def orders2 : List Row :=
  readRows 270 1 (eval% numbers 571 "
    AQadiI4ZW2CYLItPDbUInpRAXc4PQ7NtEAUBpTgDyYNU2sULmTZ2SwYYIR17/MMYrxHQBN6aL0gsT4+Bm9BPYKw4XuQ4wM
    ED46vFTfDjpUKA50wGISdIA44blYrgwu6x0OWp1u2NNqJBhcpkf9BCkliE0RFXA93xZ0DZG8hst58L970PXD9u5MjxZAaj
    nBjfH9q6VlxJGLHFbVjPJfDyh70wLk/BEYJsizHZhOlkWot4zDQtBRR/bXvYixCP1IRND4hKZK+rnDtazgFV2xcY0zjC8q
    bPVk26juB/q/h5ZVyJdtPQ5DLOvvLdN37Sm2z6VSq7u0Q6tF9bOM66a89tTAuLmEzJEsmKd7qyqJCwSTK1gsMDz3ixoRZ/
    jLsbYIB401ohFVjd1R4NKCRY64ZNK8WFbVZPPvxa26IJCe/BWTv/ZbOHHzZIRaPsYEUVDvPHPaQHTqvR5hGwm//tTPCyE/
    1f0J/LQ+fLYAdFQ63tO0IXi17FfA85MZS00E+QRe5GjgJctCughj9YEi1CSNH8wrUZe5RJH82Q5HciKbZ/C5fd4y+sf35U
    5yvLRch+g5tBJC1zKw2ndHQfnmnvpJ7SOtuWTUawzu2DWxg9dtw8ZtP0QNpt2q2+yIM6bebGn9WnYqDKpTLp04BHOjZh4F
    bU0UtRzm5sDcbAO/Lc4n8")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planB26 orders2)
    (eval% Pages.write (rows samples planB26 orders2)) (by decide +kernel)

/-- `bin × tri × shell × bin × tri × bin¹⁵ × corner` with 837 instructions. -/
def planA65 : Layout :=
  ⟨21, 0x1fffff0000000020000000000010c8, false, layoutsA[65]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 290 2 (eval% numbers 787 "
    FyCCgFJQBK0b0nJa9jnoL5abCP2ccV0aKDO8Hab3cVkDiRc79Bfcd9jHGiQvKpNsqzBbPVao+eQOJ+dk3qUV3FREn/H0IT
    b8wAAJP2Jcrw5FKjhLv6bv2iVu31uINl1sT5cay27fWIO6XecQk7ps2ve9/y291Tnx/AmlxHzTouNwSec6AWtA9dpWgVy5
    NOWWS9Ni6taAHU3xyDqNLoNhKIOwV2bPXBFAE1qUPLqppIVajflPwjNAhfw+2o/YFGcXQ3LgOQ8Tc7Ma3Gu8AYeoMH1Lr2
    6w6nSYqNl9bdARt7hpjcc4uuzMl30f138WgRPP6f0yx8xGZ3fBP1O2Lg7dVOmQMVqMAxu5Z1rFXeC6LXNrZrZ7dzCBd3q7
    6JNWfeEE0Rl4kdy857i37u1yJ/b4uF1FucA7NHcfOBFXsevdVymN1/OMn3fUgTLK0/vOXnE4tXxKMl1dNeVlml3FZLvvXb
    KCD7XKgSntgtKOpq0Nc6PB3/a6qT932uA00z5ZygmYp0F6mc7VJJ9Ss5dQm2YmaECDz0A4l9V9v2cDxS4beWCoowEeMkpG
    ukJMocOO6O2qbS/EjnrE56a7dWq8UxpexAkbrc++9BvUaABsAc4397bUp1EIiYotxSpPvr+0a65u7fG7t7UnAxffzYQlf8
    3hkT/lB7okOmZm6pmqnMOeZwXbUwqOXDJIcmRLVH/3NAhquzlMnMqjYHNoI9f7IhwLdfNLcHjjVYpsGz8xRm82ppMbrT7U
    GizUBUOs6Cfj/tLy1lJslNscvdosX0l7jaQRbSxMbYIYTHP5gBtobks5VuVmaz/Vz7DogDADsFms4en+dlFtcgHJZooyJ8
    zK5iaBXktKZeIx/UI5ASyi1hRosjNo96z7dLzpQnyhYkdf6Q/8m/FjnDSC56tRJwjDoTnXbPitAoD8NTt2FOucpkHD/A/1
    lP21QI5ULwZV0MAnYmQe22u+fMDODfCVn2A2TQoVcDHQArzLs8W56dYYspyv67au1uq8p9CyDxiMLqvvez6hXepN561KY7
    OZx6jVAt70cWO7bxxOCfkOG0G+ic9BnDAdjOpmLzeDgQ+6B7VTtuJwWRvU9ee+VYtlTKX7MHVmvX0DRvl2ufyZ5C5wNSDG
    ECA9NIM")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA65 orders3)
    (eval% Pages.write (rows samples planA65 orders3)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA13.total.add sum0).add (sum1.add (sum2.add sum3)))

end PartA14
end Shannon.Flower.Wide.Certificate
