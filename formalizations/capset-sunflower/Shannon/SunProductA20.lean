module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA19
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA19

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A20 -/

namespace PartA20

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA0 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[0]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 132 1 (eval% numbers 157 "
    BkWc9q4CtSH3Qa7/qqlG7609pfsOzgpM09hxLP0H8zINCKsyam9YnCQ5r7IKaBtMANkK9urpfrNQXc4rpy9ZNDAMPEN2Vo
    v2IPBcXPcg/ObfF/TbTSsx2kmXlHd1DeWRwVO9wp/Efzn/w6kuz+wtQSiOKy+9JaVZx7BlhZ29Xn3rJjjNVJ9ADK3n7QES
    +NvYZGw/qRtCXaNeCf6uuAAOTTjCuyJe5b2L5")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planA0 orders0)
    (eval% Pages.write (rows samples planA0 orders0)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA26 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[26]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 132 1 (eval% numbers 155 "
    ATWS0ZCDxZmhsF6C6cMEQi2RNUnUNM7HDl+lAfU7wKvvgiaSafmD8iX37IfaMWvHUTAanmBpJYhmvspxlsVhlvUygZYobA
    61Xp4+SKT/GcLpCul9g+U3YPP3zvKU6am0qfvQWOBqlyDLTOFY0oNxGCJit9bTcRvwDyD834AAABGWhdkNxHu8pPdA8xNQ
    +F2MUEREAhoE67TEIKC7/OLzLDMSO+pABRX")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA26 orders1)
    (eval% Pages.write (rows samples planA26 orders1)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA6 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[6]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 132 1 (eval% numbers 159 "
    ADuJhFPFPfgulWasH1FteaDx+tfyUpmMYV6rdCXvktxLq4ySgU8ZgP6QXErNEbRAAfrNFYPCp9BOA05eQeVPBO437bALNF
    zLQGxI1mGwi+DNHhRH2Uf9QyIgpPduGJ+9+5zEx3GZAmNz1IMalL8RgaAE1/WTgZgHBxy8AAAmMDx4dY1OTnT/NOcQyYOq
    9vhapc41iJuETpZWp+Jq82JqUS2FBbb")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA6 orders2)
    (eval% Pages.write (rows samples planA6 orders2)) (by decide +kernel)

/-- `corner × bin¹⁶ × tri × shell² × bin⁴` with 997 instructions. -/
def planA81 : Layout :=
  ⟨24, 0xffffff0000000006c8000000000002, false, layoutsA[81]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 297 1 (eval% numbers 623 "
    ABbFQ7wBX8uBZEHKfmNU7NmJS5ga9oEbn2xfJ1M7SJDwJlkTkagkw8vF9nmTi1Fi1S4jUEmcE6ncIo6O8BKqzjFOIxgiNB
    mTGVK6oPs1idrGC8tDL+23TabMAYZ4CVeAdMoJe8N8rXdRsz20kfO2QC651TW8G4x5FfC8f9HzeyDHh8tiKXPKabMie8dV
    BLZFRGNBVecR6pmG2e+H782wANSD4LZbsMjN4Ad9imwphIsQkRYODGxJeMuTEgXYbQdwHeQIytg2dz9+7q3kh7yY264DSu
    EKyIA3mJ1TiaQ2N9gqnm2ApAzRAHlus0xxd9VNew80NTmUXefzad/uJC0yCnvYkeUNe2+ByHTW6M9nAnyVgCwMvqDeMPpa
    reRUuhceuFv9dh1v/WYs1iyKpk6Ct88Bw9T/LDPy6K48yHHuuxYCUWHA6zbHsRSPESfFwx1DWPbJs2aCQyl+AApsdu1cKp
    ZNKL8wie8M+U+QhDg+tfGzE/rmPMOz9Y2/myquX8yF3FREUXtVE3gJZfVrniYF2t4nRBm/KijPYJrxide63Sz6ekXvocXj
    qvaXWxBdH1XEaaIA2GI3fiiJHuCwrlV+9TllRnAtr6XjRmzxo9XF9vQq5WUa4zJAVOUVq99NB+oPVX8mzjGSo7htnTa79m
    ZC10nt0Sr3EYuQ/vzWXtc3SFHxhhj+vi600GKYTBfoyNmmM9HHqYU9e4nS/yxiiq51AsM2QEwGf06eJ13jxm1WCBcC9Raw
    9WlkDrYoNrpHY")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA81 orders3)
    (eval% Pages.write (rows samples planA81 orders3)) (by decide +kernel)

/-- `bin × tri × shell × bin × tri × bin¹⁵ × corner × bin⁴` with 986 instructions. -/
def planA76 : Layout :=
  ⟨25, 0x1ffffff0000000020000000000010c8, false, layoutsA[76]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 308 1 (eval% numbers 501 "
    AAcdEuAEBNnAtOqtOObsGM+4ZBOL096MTkViK5xi6D91DAPXAjA1L2MUJhV3zI7UtiIrFTb6SGSsjPKFhqNZ0ZTq4VyohN
    oyNeMBA0gj2CSvcP050wAXMrz50XTk7C3KQJMBQSPfDOVnRHSCkMaJxKFTQkyIdzYFfpfU+/LSEcYAZCj8ywX5P7E9sRHC
    jmayuXXqqiZ5n5WM/u8mpdRVIyxCG58vsBYZA/gMU4Goc2bWfMlVIJ2+O6dZQVty/lS5vt3pdHLHGSaJbP0OdDqRsfJ6r9
    2xNR11CqtukdEdO2sh+xCMXJpZ0FBXX6B1YpFmhlUQTe6e9YcGeps1LSbDnJf127IBdyZjQq1yDTgWKeU/J6xlTOHv43ES
    zS8VIEfQa5v89PtZkVo92ZRJY6Dgq2X8zyzwZow1ztwNTJZX2cHTfmebMBNDNZT1z7Z2pB7GGWE1m1WiTvL1FSik2wYUZB
    TQoVXlzwI0BPvrU96UJkBUNqJnJtWwywuaYzxRVwXsap4xiuH+jvXkQNnZydnrgT+XMv4Ki8TMEZbzMnxs3z2x6XbUBKeX
    S3TxXv8NGVw/Uol98cvD21T/bjM4OhQ16xpNnt+ZKNVHwbeNJWKnuWXKohJ0XiYBlfffgmbzxiDFjlxP+VAtvaJWmgdP//
    XON")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA76 orders4)
    (eval% Pages.write (rows samples planA76 orders4)) (by decide +kernel)

/-- `tri × bin¹¹ × corner` with 348 instructions. -/
def planA23 : Layout :=
  ⟨13, 0x1ff000000000000002000000001, false, layoutsA[23]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 73 1 (eval% numbers 169 "
    AWVBoG/HvN7j//2FIWw2SemPyrofxLydadMPDU2lbWijUWgcUgWLNWdTBFWuFsgVxgAZRb0Nub9wpfWjl9xfjBSDsb0qbD
    bERzbWVea9vclHPYVxaApyzyeNM24A+FKaeSro61Hdlo8HkBgxoCbqdsBjvrrUj6eYe0VbzmvUVNq4KD7yR1SmPgXjKc5z
    ZFFpk/0CggTVDYK60oG+b8gwOQ5")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA23 orders5)
    (eval% Pages.write (rows samples planA23 orders5)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA19.total.add (sum0.add sum1)).add ((sum2.add sum3).add (sum4.add sum5)))

end PartA20
end Shannon.Flower.Wide.Certificate
