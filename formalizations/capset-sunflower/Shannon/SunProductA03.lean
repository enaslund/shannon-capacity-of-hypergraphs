module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA02
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA02

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A03 -/

namespace PartA03

/-- `shell × tri² × bin²⁶` with 2,376 instructions. -/
def planB0 : Layout :=
  ⟨29, 0x1fffffff00000000000000000000004b, false, layoutsB[0]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 843 1 (eval% numbers 857 "
    AsPBKzu1E8a3d2jIuz/hSAprEnIPHm4MPzACzyYiJElVMm1FZ2jBuCMer9oJblbDyatclFHL0VGJZ78NJUnfEAUQzIbtgC
    njE+83SnUGr6QIAQGAEFy6tD+F5v8ioEPNtkg7xi90aPr1Nac5SZxH2QpkXsNXqbby0WjSSOB7EpZjq/GbxEKINZrxrvVW
    SN4wBzBOQ1++g7UAwDDJUHe0LTHEhU/4AAAAoCAZuwO30zKDpWrq8nNrbJfnCHt5BTRAPINHA4exqaEKn4KwCteTnSOsmO
    c7mm1NmzFMe+nrqYH79RKxN8PWwDgO5bz9KmE2EJ9JziKHMXSjHARX5j41241gikWm1Xj+VSQGbgpHBNhKxmlOEfSFz0FB
    d03wMfRlDWR/6XWJTtkmRN+yRVc38ctQqjY62G9FI9QCgYit7JHXxe3CfpAQFRsIgWeViZ45KVZMFG2RzZlTQwmEWVmLhT
    DQQGibP6dNG0G7VyxNi1Yelx+DNww2bxRpaqoc1qK/3hvIyLuJwBbCFGhdfRSzxEpf4aE9QSy+Q3Zkle78dY+BLSP4etcp
    Ioj7X4F7zhAV++hmpeG0vINAOgFR6DbGiQ7ywcbAgFJg3g80UZ88SLYWBR1xyYPCK/Q/HczFG3S96W8uULgb0yJCZ92Z11
    2zD5nFwCQvUen4Z+qcsj8Gz/E7nN56wIkh1EMBNCd9ilwPebTgW5qWqAKzPc+hcKzpfCdUsBoX+P6iFya/udADrCXeMvqe
    IihNEhnI09rrUR8lGOhuYfX0o8z6DqMDkMYPowmPm6Ut1E3/aOIHeOUdhdlW51YpWoHgtKVKpfAX/7/41V1g5YG4u185Wd
    ICR2xtJHzZ4N3pUCTG6nH29bbzcayAnpQImC2FQrRiHCChIjMwxn5sXfCT0jpoiO6H0BHnW+y/Fudmz8y1fUp9H2Wy7R8o
    QIKfChCkO80PJi6LdEn5sED9NKsIbBsP4R/aUByForSg8B3nvrIBYDcW6zXqzGRcdVdiSklRe5byVphXsRl10y7Wt+E4Bu
    ctryjFfIJfi6/8C2KTw56AyxEyo8b+fLRNJ7KlhjZYzvR12pZQ4MN4a65vuI22u4ot1qpjrmrdXPNi45p3E3FpOuNgJU8w
    iCaEH0qG0kUJ0Mo9igTGKDcIyhBQgCyN0HqBmnSmqXT8oUcTFfCwfS9G9ubMsLmme0yTuEuSulQKL9spM2f94J8gBuXwy9
    1QYD0szdqX0TZqB6yzk381eyHgdKTe7TjBR4Cy9zAGcUFUrqMyDsHSwdRLAVZigok")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB0 orders0)
    (eval% Pages.write (rows samples planB0 orders0)) (by decide +kernel)

def orders1 : List Row :=
  readRows 843 1 (eval% numbers 826 "
    AEPJUd9dcdwGlbe+TLztwNIrOflKewA/PF4lQU1hn2nJeHISvFUk3+1RZvd2fq4JYw/R20RghyCGgDft622+TEOE4SsO3K
    ZekghqH2cHvgoUAS3Vp/icymarWXO5uauXt6sOiLIxRjq4Tb2uhFy/jbYszRNC7y+Oy86kr1rXxbRZf8E+4sa/IIUh19oN
    rgPwXlSL7SAqTYu3J63wyVmGkuF5c/dZ2rEz6AAJmdQLgTwxHKF5/FgMOGJJpSxccVRVEB3qI2otVgNy1fIlg189RH9aGm
    T6Ox0RqyohaQZxES70ZA7NZaRtmDWplC6Wv/sT/8JPalC6jtwTMt2OMIcXKWaJJhr+39D13rAKPBmC0CF/+l1THQJ6h7bM
    NVjhMvERw8WCfYzUxhJozQCf8P+ZEekJDq8/CdmkVMPeKHumyNwBfP4ponObwkosjVnDAY/30zmyxryesHYLGCHtoUIdjW
    P7FOfKN82ayPvJa+oRB9HLozc/SLP1NVk5Sr1ulOS0hsv3me6/Gvyu+PAAdQNf1TDv4pvt9eqWPQlvvLAwiLxAILdV6SDn
    hHdq3Yyy0U/F2tMYc1hzNuVWyaguXpAttKD82ZKjzJVuRKynqwnD3ONj9LCKV3njxJ0EvNNdiqi8og8ubPpJxfQvE4e9F3
    psUfpYm12FwlMJ/peE7Q84a+Nn03nX6aP7rfLWCHJCU91SYFsPec+qIuQPC2nRxClTf2SSil95ai7Mtno0GY1vZ+qvQTJX
    2LeXWEOyi8GA3be+EHQ7kfX+s01bUvRlzZ6KvGkWLqcHIxKPUt6s8Y00w6FUTE4VX1k+/yWatPT6rL50Tjl3BArLG5PjtT
    +EYexP/QRmjISSWti3t6pU0+n0JX1tET3+8QX+Pykwy+MdE2p4byT1MgsTav45aKrvmIFKEI65UybcOSj0eNmBU9t4BgVL
    EkBIeE1d14IqvMHmgkG6N7E6CusNvaTG+LwFlkWksH9aQJgQrTuuAm90zBfGogYuqZLZThj1RdbsjZtgZHl7VDwHMKkpYZ
    qDf6Ks+OOCn9nDeYqPt7APFAaYFKn5fzRUeIZ5CCO4Yk/cE3z+5TWiL2ntk/2AjuwIiCZhySuPe840icJrUK5dIgo40PGG
    irqznvA/uwtN17ChwD+qoQykM9QzIg5ZsIcOk/D+/5vwczCeX5f26hZgFKRcM60F8Yd4pMF+6xTcR9Y1Xmr4ryYtV8eemn
    aoMN4H7k4UwcxIF")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB0 orders1)
    (eval% Pages.write (rows samples planB0 orders1)) (by decide +kernel)

/-- `shell × tri² × bin²⁶` with 2,376 instructions. -/
def planA82 : Layout :=
  ⟨29, 0x1fffffff00000000000000000000004b, false, layoutsA[82]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 843 1 (eval% numbers 886 "
    AAYbHqp366tQsCeMIY7M7pDAKzlvvUTUMM3xsFrPNbcRDXe2ZfcLFa5QpsMqisK8IO+Tt989ug6PtViv9toqaCdR/psLvt
    FC0QABdFBv2zR5/X7W8F6A6CyMADbpdsSG7AiDLpSHGBA23+Iy3ChKvSrXZEBoLUYbu8Eo+b/+MMQGpLC0TTkfs6U9XyR6
    PKLbcUKLkLGjvZdH4Qtf7pLZq81Gidr4JeYIYD+AIAAJE35IKvzqHv3h5JAa1IswXC0DQz78LOsWWaK91FJcJCfXi6Aqux
    sHlgC69lpKeDyFrlJygpBr6WrCcqCY6LgoNvqvQxuCT9mHMfW4MsmgxAoZpjRszYTfIj689q7Rx9jLKfkVWxE6hVe8qSDq
    8pD4YpeoVqeX5SFTo2kQFIAh+TFcktd76fGFaq+QIM6JfDF/CJOph0tSw3pY8CVpRBgGoT+LciWRsEpmb74dbIJOW7I8ns
    z8Pej3w9DepTXTLnpWypsg9UcPCZs3/Lo+UKwYhFeVe/BZwXhCv8Jy47WZPtqALnKetgh6GD+LDFJilnXimngKmHiOKKMM
    3w+XoH2lWFma3eMCYSkTg685Qt0HrJq+AZU5Fmtg2UJwLf2wYN/IFJkS6i+flGL6WTD6b6An3bsxz3MEqZ3EObMznaCqE8
    SEF3C34+ZazyCJS/Q7tU0lUdsQSHA4aQ0I7h8MyFSnWBFiCIANK/jZBRWa+S00IquiFF7XShYXz4UtXiSDPX+1a5BLbESA
    xJfiyRr8uSrzctv8S6WssUrdBv+5nsp7W/Pnn/FPF34VAaall4HvxUA7H44Zo85b2giw+2QEiDhex5Kyz+FlX1a+WG/Yly
    EV/Z8Amo8Pz0T31wERoXgJn8q4A+B6nNwHYWbZb4RnGoJQb7oGkBfC5+uhIClcdE2ct7texCQObZqUzLBX8sbSvSvhJR4D
    oh2eT0oa2bfiV2uzZKezi2pmqMQ7Fo6P9fmO2OVLyAvTb54ylEr5FlmSnNCxhr200kuago9vsaAX9R1p7IID3Q+hQ/IN4Z
    98eiCaOEkjfKv7l/xUvhHGtG1kYGyAVM5JsiwQnJqUwb1BWuWxclmvsCPywfR5W6o6DJvry7rIvMxLGIcJ/rNRlGUrP+UF
    VgEDdUuXKwQ2PbyKGuaVYwKraLm/aHxjRYEcD6iO6GFMZZykl5w2fb9UayaawR/NhqPPJmlpdUKiAymeKfuGNjTI04spg9
    j4YCnhvJr98xIJQsvCwAmn6NmZ4SX9pA6suBLS5sKsZV0+40Mj1O9h2PYKKYs9Oe/v1d5S1Vn/HUYhwnYTHprT0X/dP4F8
    NVYOy3CQf")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA82 orders2)
    (eval% Pages.write (rows samples planA82 orders2)) (by decide +kernel)

def orders3 : List Row :=
  readRows 843 1 (eval% numbers 979 "
    BSPV6l3CAUyFjQbZ9J72qCe92sfDcNuEZcaTqgYcy8YyPu2h7dNXTgLae/EWbDxyVIgddGnEQB1AvgmzbIon/tZjpQHrRN
    DGFnxmL/2BOhmGM/QEKU+QH4uOT+dJmF3AAGkOPAVKNKeHKHtY1qVl379wjL6MUdYxkjm7LjVapRrUwkn0y3Qe6DTy8j9r
    t/W3G2A+Nh0ztFhLCpaNjeBO/7iB+xRTy4JBFTOKm9uAeSNL+gXu7kJzlT2NLy1UC/j54uMP0InHDzRGqD763REORU0H0s
    W6AA8K8DKnxcuCzrv5eQjGKU3Y0w8GD32qFTP9lkmCwtwujHwkmZxWILvCNmeogMxQzEQ+ZjhMOhhmu+fO0VBHfPhrv5Pc
    pGZWsFs8mHl9hiFEF1PV6jl1+pm7RmgE48BmYIioaM+kCyDXEXtIJq7LcXqmTS1cI7Ow2NJxImkQhAGW5AWAWE0kNc5BYY
    A4KyIRhIHeD5NcjmSa+qCj6Hm5g4ReFQ1QpIvQZx42WWE266PiRtA/JAlWtSpl+RL/C8ugkJd+ByetWby8PVvmz70rlrSC
    YDdWTzo+kwnNNvpSaio6M56Th4bDGYB5r2c9ZjsJW7qNWtuMjDaaiLVBLW0LGDyo1/R6dU6NAXmwbNfP0ctYTYkcvIX7mD
    psnKI28fybwrAGbo6uCUy+spnd7j0GyhcCjpi7VeoWtX7r/OX/NLwRrNmyJMHe8jWIwLOjAhO9yf1aZZn4p7hvWdzM+SXT
    tfx245BJJWxM+CaKWK9WUJlzXhQ1X5QVuLKgP/f4FyW8eEzGbtMKy/r/iXLAWHZ82zEDNcj5e7pDYXzSOfKAdYDJf7OZe6
    oPv7MvaMxZLYbIQxSkKaM/LdrAwlIaD17No0Wpf4AXmfN2mOde4Yg5ANXakEN1TvpZawfBTt/UqoQrQy7qWLg28b3CWGZJ
    eSycrPOMn/7w8c4hCs0kgoSEqPlCA9o8u47iotlbWBCG0l5IO+th8gF2EJBh07vor8T8DB345J5GhDjCY3oIC5deYw0o19
    Wx/4HS8KdCS6S7wMeSYOzR8C86vX0G6mc5sN6QgkfPN/YOxCJZ3fSlhZLF8kyv3tqsB/eqxm7TZkzBH8tHiWNLJEF+nrq4
    7XGKk3YD9594zkb03n4ICqmr92zZ0c3TD/Ecxig0rmia5BMxTtz2/+ujsQh4VXATJpjyhIDU3RKNqJGP7hRzvO2i8CmbYw
    1D0hWEXqP0iYHCxrV78TBjszmVt0vLt6wyxiRlUORpZonD7lYnsNxrahtZ2Ky8Ir1CTtS/ngHAN8J9i82jmG7Dp6YRnL/X
    iLMI+h3TXLETIEBDQ5UBt6pAH/kzeTiTdAx0K7J0zTGKHHW5tjS8LSGy6BxgNMv9ebjAa2ekTR4DV1A4GVLLGpbw17q6ut
    +F3Ro4R5sRXJJsdguF3y1UvTV2uSay6rF/e9/MTTgzwUabbLn3HEN8lBryoDfkOLe4vzIY27UJhija4Q9WG")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA82 orders3)
    (eval% Pages.write (rows samples planA82 orders3)) (by decide +kernel)

/-- `bin¹¹ × tri` with 442 instructions. -/
def planA4 : Layout :=
  ⟨12, 0x7f8000000000000000200000000, true, layoutsA[4]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 67 5 (eval% numbers 369 "
    ACTbhQPRSUKBVQEgADAbYBMfH9HIQDJ56XbyP7Q8QOUyVEqqksMRT97P9AVR5B8PN8X0vbQAC10D95FPoQncME1IMbTJxY
    0oSMxYHhuM//FETjamSm2R/gEKAbqD5v0Nmm1UqDubAbuTwONT5FtwNr+5UIZ6If70Ohg+8vPPkxnTXcXE+Wr9zsRCNyz+
    lFxJvM8QhgrzvzO8eK16r1DzSs1eQryAdbTDO89iHkkbjJsyB1cMBCB8eHe7JhnFmut/M2LX1B2/HaXohyWM0+Zl2TP20n
    undFrrQjw+2lO5OZ9cmUo1X3W/7lmTcr2xkb9Wy2RWJo7WjZwmYp4HrhcI0lWw5ljqmb5l69zRMXeVPf341FUZCugoFwEt
    txAI5R9H6E5K3LL385XLkSS08LBDK+2/HeHtmBhkhcnSO5mRw7TIq2/f7p5zUZpOs8Tg3ifx0tUtEZG/qblIdobZE8cMFA
    x3853he7YY53vHlc6IqZGgvCJB+bOAjeR/MNa7Mwa2Kvgzl/XsLAr/OVAA4ObAMgkRyTw8kx0aOH6IAIZ6l")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA4 orders4)
    (eval% Pages.write (rows samples planA4 orders4)) (by decide +kernel)

/-- `corner × bin⁷` with 187 instructions. -/
def planA42 : Layout :=
  ⟨8, 0x7000000000000000000000002, false, layoutsA[42]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 20 3 (eval% numbers 134 "
    CQNENy+XrIXlC3GD5gglU9sHXvsNAA9xeEXOUisfbI0K3eUaYF5wR0j7NuzC+OwUmFCBYNuUkVDh/zY145y2Fau6HDpwWW
    S9HuB1QeQKb0c4W1JkdNTAm8kIrMTcRBJCWo/9ZiCp2RP8CNCWnb9ypCnWYGGbmJSmbtS1vfRU5+yPZU+vcKifpO1p7Mvx
    5lig8")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planA42 orders5)
    (eval% Pages.write (rows samples planA42 orders5)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA02.total.add (sum0.add sum1)).add ((sum2.add sum3).add (sum4.add sum5)))

end PartA03
end Shannon.Flower.Wide.Certificate
