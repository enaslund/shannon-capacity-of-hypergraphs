module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA01
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA01

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A02 -/

namespace PartA02

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁵` with 4,398 instructions. -/
def planB12 : Layout :=
  ⟨31, 0x7fffffff000010000649000000000000, false, layoutsB[12]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1393 1 (eval% numbers 1607 "
    AWSG5YnoC83JW9r+K4Tq8AO0OTzJlOmLZVpXh4eDSjVdfID1T01WSGsOqwtTxTjhLSuIsDeWFexYgzEZK56adtl2aJ5JFw
    bNOBtekdUKB+kt4vzkpdPNd8b4pVaC784KADVwbKIwUNlpd79Sc+PhkChpI9Z+YnQmRNQLdUxbr/QIpMAOtDGptmhIArI3
    5YcJ77rIPt47D25+0oXWWH0K9PgIPmpbMTELXRmB8N07h8GJRELAaFFtOsTDixbqCdorxrJGoU+llIIK0AClQVJ/7kP5wV
    zO0YuW48BQzvIu2CmCdDWod2KydeTGh3MFZBtmfTDQg7tNN2gniAfT6JhzaWqJY0T9o8mHTRQ92pgBvtaRhKkKcDf0JUfe
    Ix3O01u3TwMt285nSU+39pxFlTUgEJi3hNvSRaLV4XmMRHA8wUtuDjoxyXvGCjw7j+VHJQvYLbpXI+LxRKdJV1uNkqxYMB
    CaocFOQZjYTpZko/UdBXZzNJXB09IXH8qRqzEnZRfjF571N+h9Wm2+D8e+vUnYOZNKV9thP5ToBVuZ7r2nWo9UItsR9m91
    66H8NpWftL14gMJXQaNFfPvBtiB+h2L5mmMjFwTayPVUkmQ6XL45qhvQ6asjklMQtd5Rffp7M9dCWKk165qAY1ki045GQx
    wkXEkKMz8VUZZZUyTxtWmJZHn4pEFQhQZMDKX6GLdwJ+9/uDSvwIvfIq7zP5KOtOKTux00modtrgUstASZP1iMd17Bhcw7
    bk/HPGyDVCTQgck5e1TygXqOlY0OW51YTaseKrYoKaCB37gciN+4dkiEq/+WSAQwvh8uq+coTFV+qM+z7czv10dsrYKhHu
    gCzaR88OFjWsQfaDPMokfhxigmxaKeyih3dlBh6AU3Qg2TL7zupc2sxFz1Ah8uhANju5FzaMUTS7gFEMZHxRcKsCXWxeWz
    i1nRl3fVwTcPHt+96PkDdB7WGOABXidHpyozNiKFp6qhQ0DpC9Bqz/kcRI6wz7Q7xIUk4MuyftUXTcID/vLMhOyLOjfv9w
    Ey2xlQPOF2MpmGx5k05SPz4TnxJT637N66V9RKLAW3bZTvl7G1PkohqdEaXSM/tcgKchYur+d+cG+/dzmOWc+70MfQ58zD
    f0bxreD3aOUaFzoCyFv4VQUMyFBqrCKwpZFuou7lumeFn+0J+UJC3/gVxTwE574tiszFNFKKysEvl9Hy95aIVHSm6437xS
    rsO19eMx7J03W8FnAR90XFAd+6b0OdoFCPf1CsEXPyNCNijzDFmH+DFCXglhneLkRUvgTO+m02AK5xTxwHUo4Yg9g5+2IS
    pQ6rtPXdKD4Vc0yGyglgFL/IALhZpwU5/fHaPjbTYp7yhXg3yElH6bTvmSZqlLgdpDKAqkrsHceDdFm4sfrFUWjBpZ+ZlL
    flHIov8n3tN3KLthohRPYM/Nz5VCIMee/AHKUl8yP0DZHvkGadjS5Tk6TDmJnv6py8Oc0XIrp8nyaRpvd+8Uwmc2RL476T
    fek4WKmhsVuUGBKSSNltM7WNyV5Nn7EHXGH+/QIBFcKCESvGzHPhvEBYbpitNXW84gjNlietkFW1IPWTOIDHk0+K5mmRNS
    tdXDGi5IK7HdClelX+WSbY1sAAmcA/UpkP+EeKWMSRuEPP1Rs/jI1cLUpQl6rBbMFaalpOoONIvWFcYdz80z32zfEGNjRX
    kqMyAJf9tz5GySTCc/xDYKqaGS9fdf/UNyqynLLEB8CcTYHx7HadjGBR2S7EeetCIui4PQmKWHcZlMBlfDe1JJ68DBq8jW
    GrnvhDz3BYjF8khk1L1cH7j2jt+Pl4Y3KF/myDMQ41+gSf0uSIhYT98qVtDRrsbKlp0I4Tret7TcChMXPr7fCPg9PTujvJ
    lfCVN7oxcLmgtVWVjSXoUAzW4Ej8mTM6jRA3pxDXcTN86pA2KNJL29x7St+z7bzzxO8Sn1364gFdjq1BqX3S36Terzx0+K
    3FpJ4sDZHoYjAEma8QNa57HwD2JUdTJ4++ycSrxmImPj+ga/GTwBi59hmsG1TCaDGXwaMyxgm3xBNNxcDwXDLeQ1hxGSl/
    08rxyoRk0ck8hf9k2h63D6eGaMXOAiXoOZjhk4OhzmfxsV0/iegIkCpQ0DT0S6fzb1CLCtz8ExMX9+26eGtenfeC1xyaN9
    JnFLzIlRcmb2N73wYfKw8H7jycllPDt5cLRFkRN7OTfr+Di1DvI2QMDdAW6wyyp9ThDc+c/0g4F4G37R/5xOEkqpOIVLfC
    DBofuEVvsxsiuphdPjOlSBdq7Z47/IJ/lAhdpAsuBE8IicapP82NfC8YNz4BSIrnPUCCdMgoBOQCSXh2cTd8OrCNiFvJPe
    blDAJgUrF06VKbQyDuAtpuMRy8qQfJsqPqPxVGMxx5+HKeg80+tIcAE9BAb900iYR7f81RX8+91dnYJQJIqjQVuSF8nNZJ
    VC2I0uDD6iqEnm5O4h6B6u7rG7hw6ilA09Xf97fpIlVmsVx0QHv4H0tXkAyFnHC6f6gKP6912bIFroK0OgraU2p+BsBhtC
    3QJEOFLrteyLHqUsjHHPmM1/iBoDvDhqfTg8V3KKb9zwQiRJkGS6Kf+MltUyLlNaL8+D5XL3Z6hLZK4+/OT6gKc4NpfMlu
    tGJB2qsEhwpBloZ")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB12 orders0)
    (eval% Pages.write (rows samples planB12 orders0)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 895 instructions. -/
def planA1 : Layout :=
  ⟨14, 0xff8000000000000029000000000, true, layoutsA[1]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 129 4 (eval% numbers 435 "
    A2WOFO7bD9xsP/Go5bcAATufG+WFlsEmLZfbxa9JQosZ81gdhjPUWbPKFbKPDdZeWwyw4HONqBg99M/6p4vT9V7spueF+W
    +C09OIQ5A9aIHVo6QJlTwXYA1gASATSmJbcWBbO6C8ympaZDaDgORib/pe+S4I8EaU2Nl89yQHtxMkUHOYBJSUXZmmU7Xj
    qzDyPnefw79yAFfqgjN4os4Gvf3wRfDSNToTewnrrJHjNBjVJamHdroYK5zskhKJSVSR0ow2OmhUDc4AF3NluUHn956pZO
    ajWttmUH205iFn14n2wC11LxeVJUY9N9DGVS3ZK+z/RvP15eSTl/6uBxmL4Sfa+hJCTzz92XgwsjK7OXNA9mIYuwnA6/SD
    DWivDyso5Qs7b2UInopd+yGH6rYC0Jpb15GgHqQJi+q4k7uLbDsLkg1SuiUchCHF2MNK3kt6A2m4GaIVh1aui8FEJIG3Y6
    /P4+fbcIf6c/GugKaVapr9CZ9qd/ODm7NQ/OywvToRK/7nP9VPd6Nfnn6Jvmoo1rkrqGHBMPBkBiUS4Jddq/PZFDS1PU6+
    c8jZ7w4t+pJUUZpzfR0V2Ly5vGbXT8eisqshENwCkh0LrJNDftYyr7TkhAgZ5PVVhzMm/VdbqZrmt514rP1XYVV")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA1 orders1)
    (eval% Pages.write (rows samples planA1 orders1)) (by decide +kernel)

def orders2 : List Row :=
  readRows 129 4 (eval% numbers 416 "
    AJ2Fobp2KVZs1VJQ17SgAGgIQo5v/Z29nj22usbNZsQHb4aDqWCO7VKne3vyABwYtNxQVzlBhTA+2ZSDQt254dCGtz5SA5
    atMHqR4cOyM859AfWIsohVbQZnqCP9IoFv9P2OVrHkAwVCAuFk1xwm6AAeMRw9r2zQDgLJmwWez7kbtnM/9PWIkA4XGtC+
    sBFfu7m3epuBiL1Kif0ZfLcEnYP1tYaZeIdr1IT41etvP7qlZzek0j01Yd3NOnGSuKo8LOHHGRdUX5CXcGzIvhVu4Ex7rX
    uV38jUuhjxcZIQtb7z7lsHTxoLkLTaAGk5sCFOpZbX9X2208z/p0vKryCet71HfqL0oeVtV0JQA5L3ZmL8vEDb/tKAWfon
    2QKcfOBNITxUD4cU4LA1sExG2xlBxYHb+t5cFuY1cAC2LfZtnq3h97R7YyJWbv/ZfnIGzOlFYrr7+jVT3M9Ya+EaB2ilqD
    It5WWXyIXGa+vdwJ3pYxE3X8lQt4OL8BrUTQ5TFZIiKyk+EHKFYffU/9x3qEX+rgileq3fbgPL+adte/q2KJ3qCVxq5M/7
    2IRMqUtQ8YpLMhJ6EHF1IXX7GSPYqev9//O2Lybba7HAP2qI7Ma4hI/4Bo0ovVbQVjIht")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA1 orders2)
    (eval% Pages.write (rows samples planA1 orders2)) (by decide +kernel)

def orders3 : List Row :=
  readRows 129 1 (eval% numbers 140 "
    AQWegeHUWcn0GLfPm/0RAGAOVHV5XbVqvSA7bya2E++EzKMYVZSFba/kh+Df7uo6Q/CbeBfwwJ3B5GdAgEXxD9Q53Jj5Fz
    RiHyswe9mLGWvyfeOxcIKPutXMIHr7bbtDZsoUhWXT3I4NIw498AAGhwdsnfXpKgn2S3JTCffwuGxOCskvvj20pYAKM/Un
    uB1y+6Q4zlR")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA1 orders3)
    (eval% Pages.write (rows samples planA1 orders3)) (by decide +kernel)

/-- `corner × bin⁵ × corner` with 91 instructions. -/
def planA41 : Layout :=
  ⟨7, 0xf000000000000000000080002, false, layoutsA[41]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 20 1 (eval% numbers 61 "
    AXMOaEUke7ZB4CF8G5JwKJe/ZNVR9BBn+BrEs9eqjvs3EDXRWCNt1Vu2cjmy/dKwALDfNQEIHdYwgEdLKZTd0K5GW")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA41 orders4)
    (eval% Pages.write (rows samples planA41 orders4)) (by decide +kernel)

/-- `tri²` with 14 instructions. -/
def planA43 : Layout :=
  ⟨2, 0x3000000000000000000000009, false, layoutsA[43]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 2 3 (eval% numbers 43 "
    ACDcAHX4JJFMfifHlU0/PEUavs8NuhO+kGhbl5+1XPJFx5fTqTHV5wARQX6V4qI6Wd1IFTy")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA43 orders5)
    (eval% Pages.write (rows samples planA43 orders5)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA01.total.add (sum0.add sum1)).add ((sum2.add sum3).add (sum4.add sum5)))

end PartA02
end Shannon.Flower.Wide.Certificate
