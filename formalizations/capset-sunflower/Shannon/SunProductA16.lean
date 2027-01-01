module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA15
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA15

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A16 -/

namespace PartA16

/-- `bin¹⁵ × tri × shell × tri × bin⁵ × corner × bin⁴` with 1,685 instructions. -/
def planB32 : Layout :=
  ⟨28, 0xfffffff00000040000b200000000000, false, layoutsB[32]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 533 1 (eval% numbers 596 "
    AZOZDIv5h32o6Ve0vkFGMPW8pu0y6KvyQPzXhmdTa6TtuPUubpCVuLtRFVXMU2+kuKCUE+4r9/+PrOWloghTP5N6pK29gQ
    AZP9nKd2tJk1LOHRRc7mSIOyL3aw1/Iq4EAJLbhkrxO66CLRKA8JSdyUbKLEBS/4hxevtrSp2PK5wbywyw78TmgXnjFuVJ
    BIJPzUhTvfhi1ucFV8jGV1FH5zQIhxb9ce2myhF0ohC8+fuwWl0zWHed4MTasW4GSsdV8AdpNHGHlDLnCW1PkDajE2laHC
    uO2G9OkHtr5zEh12AQoAspJ+bKoXo9+DRXQHh/1W6+8ZachIqlYJhr80tw/w6xCqGhPdcLtO0B9RlZC2JiM4n7G7IpT8Pf
    2Ond0UyAKIobMdnATqOIqD+7jySZ/XuQpJERpdanxl2QDVU0+MzNcETdFcDflwwHIr67xjVNp/iy7lfDJvb4sxO9d6znL/
    j1nMYbs/pSZq4jCAfyDfkmXI37H+4QW02GLOnwQYAf1BWwDICW9YA0KjD27i0JMfN+PYIJqjM3nAUE1EkTl/JNGvJsNZUK
    r6QJd4fhGZgbEQe1inrL2A6fj37guk7XqrFej2Z5EMM555XrIAG/S67mZqAbyFIaAdjTP68+JwyVQ1WalyBmkru+GSg6yF
    dJOFqs37kmra1QCcnd8aG190TkYwMX6cplwdP0XAtUsA1lZHTEQLFOQKQc9vyzOwXq+LWT2WOOb5rKd/VrQk6qenhI49Nz
    Nvv7x/MLwzFQK1JG+NnOGSUERFrX9OBgdfbhRv9t1DMr3lMHuFtBrAHk6zC0SFtD3Vi8kHYaprCKycoEE0NwLIIvR+KZZF
    XgD2CA1zIrcwGqexQTmDoD0I7ISOC4T3F6DQ1IBqMojuUNc")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB32 orders0)
    (eval% Pages.write (rows samples planB32 orders0)) (by decide +kernel)

/-- `bin¹⁴ × tri × shell² × bin⁴` with 1,376 instructions. -/
def planA79 : Layout :=
  ⟨21, 0x1fffff000000000003640000000000, false, layoutsA[79]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 470 1 (eval% numbers 662 "
    ByCJVgpa5D9jHN8Lvz1U63hr0TWFMJk8/d5bZU5rBEk12JpxlI37y3hOlVlLjORN4aoUHNwPYJEW5XIEfHzOYyFSNAAbQA
    O7ui/9STFkWj8zmeJzVFWVD1Cl26jAh8+Hoe6Xo2DarNrAwGz7LzhNPHKkhp6L9eAMkWjisLrQPKZEy30PQmL2hWJmObaY
    VA088JkNoxZSp5s62mLUtNcK2dO7GNCXXN9qzffkLvjD2tTxOrWCt/l3LJL11djZYfkr9zhEYTEX7K1BpWbo3qvWRt8Ptd
    cWWFreyALEhQY/eWlr1qYT7l9/L1VDE5h17KNvOaTGJKT5nLlmB+xIT+uZESFJivYBtXi903Jo5FJvW91Pb90zy+N/eVYm
    s3RWb84RIpeYt+v/HRPWxA0Reaq5Cbb+Kpf+eFIupVniQFlm9cMV7JS1P/kuJfhuqK8FrA5PXg6qXJDMwfb5fNwp+cgma+
    KbOJ4Yaxck6iv1kXnhricZ9kPy/sU5lV/EWlLNWaVeDnuVZaKFN5FlF6SggN/+IfYdAQqH6+ow6l8l6LkPwOC/SZAbGLJp
    sTAUSnS00snFObFPUEJDVmhN5IsF+WqeOt8oAXW4z3wLCUgsvY+wzy0Joiu8a+19wZpj67KuFsaXXZHzAPhqTwBu+PnoSI
    eB1Fwl3N5p+1qTAJA++89xAP3pDQwX5XuW8ElihAF231FliYmnlpUgsDGEjA3Ot7F9g9mMn3q7WCCnaaKgJ2NIOZEOsQkm
    QQ/Hf20Xka6FTGf4mH1TfAFto+UxWUT7PGr0oyPF+mCHxo9xKozfzR7B3/EtjWVXlRgKwn3y9SoLjBNnozjveNTXL2k3pG
    KdxK/KnBCwPXmyHk+tzGvkP4Y5lf3ZO+UDgiUWT8F93KWGSmgokns/PmourazsX")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA79 orders1)
    (eval% Pages.write (rows samples planA79 orders1)) (by decide +kernel)

/-- `shell³ × bin¹⁵` with 1,050 instructions. -/
def planA50 : Layout :=
  ⟨18, 0xfff0000000000000000000000db, false, layoutsA[50]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 227 2 (eval% numbers 708 "
    AI+KwRzkzcAzYlspQNvG/+9Kt2J4HPSinMf6ltPLBC+vE/ruOLtAf1w91+s/LNUeRhMl/tDqNE3DkMaRhwogJIxjC20Gdt
    vwhEgkx7EP6Eg9mPthyJ1FNXnGDuOxTuJPTjgl2OAKMt4a2lxH4Oa1wMC+rlBzsb267WTSs+iuCNBFJbsdglP9zNCHlkAB
    2gG0zOGqZqmzWjaX/D5uQXYxJRE7KojOxhr8c8jNIJbs46ukVywh5cfPHXu/BFH2rH52JAqfrOtVSvxDQ05fDZxX45NeKY
    n/PJCF+zFq4cJDeyXueDmK4ZGdpjGTD4NV3klkbCMENOG9b+oXbvt5QIbIHqR0TNr3bhtR7lj+SmSqyplTH5eDOb7G8wpl
    9b6av/isDoYTOyXbjLzC8yyp7PNtKmwjjLDxddtAGJN4XKOiBoHvRa7N18lPyQiHx3ABIwzJlrpsSG99e79q8o8pU0ToF0
    z66StdszjNGpDKMqQhBljPPcXc5jTn0DddtLP4GdZSbkE30r66TowaZ5LlGDljkOzqBfaUwyV3c9LKhpyWUbR3lC1PuI+r
    AE+RWS6jWfWwmfRS8ciwwgowMW3O3usmzyhA/jo5dHa/hwXp+ES7YBdKwh91M4rUfvGK6q2si3R/mJ+rLmGnJSOMCHxxGn
    7ja2MduiJW9KDy3KogBTlwSFQXx/RFLuz0djMqdb7CD5uApJ14u2971a7TVKTUyD+QkorM5Kp/NThGbIh7UtNl2iwlFdR8
    lb/60Ltjk8Kq6/XCGFg3HMxbxbYOtyjvk2XYAaHebZ+nh1mKVcfVkVqS+ukWD5vnLHs4BvN5N/RM669TLzVo/2AgUjV7hB
    3n/3B9RT/ib4rYJwYPFzdJYy3Ha8vHVxJpeYiLFD+kibc8HAlyX9haR")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA50 orders2)
    (eval% Pages.write (rows samples planA50 orders2)) (by decide +kernel)

/-- `bin¹² × tri × trit` with 998 instructions. -/
def planA9 : Layout :=
  ⟨14, 0xff8000000000000029000000000, false, layoutsA[9]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 132 2 (eval% numbers 252 "
    AAuNFmktONuaO6X2qWdcaCaNbSEdYrcWEvxwn4dg1I8w1u2SjIdSov63prNDFOUAANYU0tHc1kDiB6zUgrl5moFe41DMki
    28gcziCkMBhouqbd/GZuZ+EoqZYWL0KleL3TkZ/ypJaAA69g++39wD/MPiVhvteizTqgczI/X+1zyAARMPfvi9U6VgC2Bs
    sOcIMru45lHv8NsFBNiQHJ52MtmhLwtGCQRKFbuHwPvSSG2v8BomB8VUDW7KEAkBkJ/qnuNxWqR6fhe9DqIsQdYrrGI3bD
    ZBM3mCe/rm3YTfVNjReRXM521uG7LxtrSw+XKXdwznschot4rdAKOc4BdXWWAM8Hz5Bnjl7cGwJDyhzA5GjX2lD6MgdmT4
    Fh/9IwSYV1bdF")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA9 orders3)
    (eval% Pages.write (rows samples planA9 orders3)) (by decide +kernel)

/-- `shell × tri × bin⁹` with 263 instructions. -/
def planA31 : Layout :=
  ⟨11, 0x7ff00000000000000000000000b, false, layoutsA[31]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 81 2 (eval% numbers 290 "
    AAQaJG4mYpXNksBqY4JgL8JE4w8w/63N4w0IoZyWbyaNtRWj67MKAAPyjDA9Rb3mnNlwZTPCFZrDeoax/3EZh4pTlrd+P8
    thjCQDh9b187aSSCh+ZPKduCw3+qtAsGZ1zuachUI6hMP9Ns1v2PoqtPDN4CXn3dAGekSaYnvPpLalrtFSxKy4+GEKGawZ
    TwsEIcwDxvq9tiQdBlCzWRDTnkyieswBAqQXcZAEo72a3pg3Z7EhGVj76RnfCNbG0WsQPn6Sw/+gFP8Ij/sR+Gc+Gf+3br
    4TCAfhS9IYM9/OInPtXTR78QcQC6M5P0TxWjLfXxrTvLEjdKTjzxWjkE+36OrUE61DwDrlOGKegJ05ItZ6ENC+WD0/412p
    wm6mIUFNeew")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA31 orders4)
    (eval% Pages.write (rows samples planA31 orders4)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA15.total.add (sum0.add sum1)).add (sum2.add (sum3.add sum4)))

end PartA16
end Shannon.Flower.Wide.Certificate
