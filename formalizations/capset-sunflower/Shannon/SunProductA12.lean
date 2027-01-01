module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA11
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA11

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A12 -/

namespace PartA12

/-- `bin¹¹ × tri × bin × shell × bin⁴` with 634 instructions. -/
def planB3 : Layout :=
  ⟨18, 0x3ffff000000000000018200000000, false, layoutsB[3]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 201 2 (eval% numbers 574 "
    CEdF6hHc4uZO6/rnpoCHoEJNLihgzkuL+ymo4T0hZsfWwD552err3kJSJ+zzT+C7P4qDgAJ6YEAZmeAnWX0+ZPIb9Kx4TF
    1N5v5/Jgr8h0a6YzV9cF2wvFvcUUNdirYZ6A9DeJIZp804RJd/JYLpm/yMaHEE7Tz+vz8dygkiG+CpfjZXsBggGvmqtryz
    bd07oD5MI94IN+HIDA6eQuRDV8by6lrj9Afsm16ey8wkg4yBfIS6yK+XJPCCxqkvo/TbHdJiyeRL01sJNMl7FCUKpNTTkd
    P80LfKYjAvDV/fyA07mB02zZPZFDZbekFi/nhXrmyqUIU8iRaSBJArCk1IMjrUiWGMfZvGrbt/DmWh0LJoBoZOp/03o3zH
    Uhc5PtihS2vN/YJkP31vdQBzPL2VaHky65Dpza1oMZR9lDr4pbijM3Mo5INuxR9aA4B4RXeGain4UK/I3oxAVx3bwD3Yk/
    RT3n00hnLIdUAYVlCwEludK+xsRHKGuwPVQ6VL2tkXa3qHXhtBVqXvVv7evFNfq3NazSS8l7V9PiQam9Uswwbjjqcr2YXz
    22cnWmzjIAFt7ctyQ9fMsimpNqugrTUXg1nO0rHtJPxJE2HZUcNrR9DQIQUKuGd6mOhkPT1TFeLYklX0kOW6MgItur6I1a
    HhmeUvA6NXxUIeqVISR9wDIb8qcGG+DDegO0FXpF9FYrgGKZ1hs7J8T4U4Gbbt0fkP402DpXQOVTy83pzPrpPNsKJ4R/Cu
    26EBZyHAqpkIyEIQiQLXKs8gCBOsHCcdTeM58fGkZDLPo5aUTx+1reoYd")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB3 orders0)
    (eval% Pages.write (rows samples planB3 orders0)) (by decide +kernel)

/-- `shell² × bin¹⁰` with 425 instructions. -/
def planA38 : Layout :=
  ⟨12, 0x3f00000000000000000000001b, false, layoutsA[38]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 97 4 (eval% numbers 441 "
    BUUGcm09gdevNuu9/UK6KXIuy6h5MLs1EFamQMKqy6ITIjHgzN7tVxXu8Q/1bRwy7UbH6ELGdP3TVYAdAYhO4fErmQyOTx
    fgGc8BfKLmDfcyAmHKExoK13GmZCE2uLG+WS3c2l8YBiMkjsgl/AP33H4KXIYYWWehd26F7Kod9U0MjOQ5SxWJ1HX4FVQH
    vdu0WcgRNkobOcXMrGhVXFW9l9OyK9tClJCli+j3GHX8AvjmqMa590hqT5VQAVUGDujMMjIVZDpHauJfZ1EvaDu1/PvLfH
    FNs7UP7HvukGoB7qrGI9dyJbKc8ByrfqGPkqkVF/IgK+v/HFzscKxkEA5hHWLFlbfFglIWujMQJfMgV40m6OtAwT/vTBRB
    QMecjhLpB4hEqibUF6LJwvbWqy55XaGDaygx5v6M7f1KjJd5HjJKVXv1/xwcPVgfAhh/DxyVJvSOJAFrzU3PbFGq3pd9Xh
    BYxzIFnM432x23zDYmzp5e8K1+Jsvp2KbPtKZxzNH2ENOOnLRauvvNP/oQRSXCu34/s55QU0NvQs2OjCaOl2jKA1ARxoa5
    uNe2DnraYDYBzgQRHu7wj/vVC4DZO+f8ngnU7+39/TUrawc+5isfeAUrIBjHEwej6yV9PU0QEhhNTLRUDhUdRiYvWBqPdL
    iyY")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA38 orders1)
    (eval% Pages.write (rows samples planA38 orders1)) (by decide +kernel)

/-- `shell³ × bin⁹` with 778 instructions. -/
def planA57 : Layout :=
  ⟨12, 0xfff0000000000000000000000db, false, layoutsA[57]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 252 1 (eval% numbers 552 "
    CoUZLqX3T6GtvaAbBuBHCDJuvVC7hImMRGY6dlWhxYH6bzbc2A2GY8aJ5GQjZeoGu9k3aTagkYac5JaAAFdTE1oxqMD3al
    AIx7vnss0ylzPdJAAFEwSOBDTklJupE0xFhmCS0whehlAbIy7XxmHHM6oMAKqMjSlRbj9b3DnKw1r+tQ/IrnrmoUYV7WJ0
    D7Z5+tt5ox09f9Hu002Rp1aR3ihADE+E8WUz+O8mYP7QznflZMyXRVUYD3xd4AhJZel8qk5GOdLyyKncyqG9j+Qj+tYwPA
    N7GZlZqRqTU637MYk2FNCzbZ2jEXd1d3Xyugn+UUU5qRnp+2w9ytm9tzKQKqY+kjZDuAsMpPZGb8/+XOcNGyQ0VP/8WV4p
    KR8u9XXNrCNikiTXsRDJuhgF5WPSoJ2gONsYB1+niz4L5w1A2qrBNB60X354OLQevu8OAtKxhIQe1dBHTWpGMgSIoVk7cI
    kcBKhGD0x6qnu8YIHmHwBoq5PvU/y/Qbil1Iw3DBQ33rmNWIQ/ENvxQWXvgtgmo6bpyHoTnvUVTX4eb1jp/xyaITgELi9L
    LN6Gu4zIBnNMyyp1oh0Hs6H26D3C8ds6PTthdsj9eyxHelvjxnfosK7y3avf3MClqvOmeokHSiWhRQQuxtWRq")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA57 orders2)
    (eval% Pages.write (rows samples planA57 orders2)) (by decide +kernel)

/-- `bin¹² × shell² × bin⁴` with 668 instructions. -/
def planB38 : Layout :=
  ⟨18, 0x3ffff00000000000001b000000000, false, layoutsB[38]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 214 1 (eval% numbers 380 "
    CwdW72qujokIzPOKoG0CiMq4SnqtFC1nkxyRRWzGiEaYMlZk4otz/vBcF8eAPKwROIEMV2czFTyAuaAAXPCalEvf3M3dU9
    u8g4MQAfMX7BjC1HgL+ze9Lv+rRbC9jM+q9hvDRacOILYUUkhKDObJHPny45iEUaOqNTsyTo39JfUutAFGT4x8TPe4cA2y
    fvmHRreIasQUOixrplZQovbWtPGLcFaIkYSb/WoH3jLTucFCxyZr8mV8CbawyZN1rO1hmPMiJPJczaoorlPCEHuDgSOzXC
    c/pEuS5usbx4TrofKCuIorvaFO8OrQmrm+LbacurJJpQ4ZDOOBJrUJCp3yKiWMu1oj6JnE1Ot41hUHzVKUkqmxm7s+vdBX
    DDsesM5EwJU/T6s5wrrMD0yyK9FhCIhfMgO6lxxR9AV7E4ya3KZYvM87oYWJ1IGZnDWfB5X0og45XbiRmvDaVbTu0KkZyL
    o9+oySwvl5b/cAkSsdPZn8akhZIGsMf")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planB38 orders3)
    (eval% Pages.write (rows samples planB38 orders3)) (by decide +kernel)

/-- `bin¹² × shell² × bin⁴` with 662 instructions. -/
def planA80 : Layout :=
  ⟨18, 0x3ffff00000000000001b000000000, false, layoutsA[80]!, by decide +kernel⟩

def orders4 : List Row :=
  readRows 210 1 (eval% numbers 325 "
    AA7CHYN2qwDQ8IeVyt5lcBUOwNni+itV5qNKh+abvPq75790W52Kcuo/AH42fQCpc9DPBt8g3EgGEF5fGReV1+E1bUvAiQ
    xXA5vOp2e28Ig3F5JiYFY8OWpyyU66tKNP2m8m4l7O1LjJjZuLN3ePlx/3ZWUHmD4OuuSo5qx/22XfCzwATAd9Tyu6tAn2
    58QRG2LNRi1H5n6NxZA7LzvwXY7QTQItAozy3t47tSY9okFX0iDrWgipXbNyE7tgG0Jd5x/JtPt/GtOy7OTyVhOMecYe8q
    ZFOKM7j0FABUXFR2yhEaf4IZlHJ4yIkk2qKaqsvTnDZXpIqH+abBfOLORvnRmohg6GhxsyZgZ+AYo6/qpbvTu/io07d8YG
    LaVePXZy4/xOYYpwd9tdGYUqgt8bNyp2GGUIgeAEBJXfATzr4wsEkPRvGxA0WuK0x7/uMwB/bEUR/6QZnIN")

def sum4 : Subtotal samples :=
  subtotal (rows_ok samples planA80 orders4)
    (eval% Pages.write (rows samples planA80 orders4)) (by decide +kernel)

/-- `bin¹¹ × tri × bin × shell × bin⁴` with 628 instructions. -/
def planB39 : Layout :=
  ⟨18, 0x3ffff000000000000018200000000, false, layoutsB[39]!, by decide +kernel⟩

def orders5 : List Row :=
  readRows 199 1 (eval% numbers 365 "
    JgdVmzf78cRLc5Get9NHt/RQ7g5ovFaNr8eHcjjdGamExCJoS3SFc90WtlbMZOMA/GTVMEvfrIAGHdlmHXmJoqMkTsMjOy
    QjOvJOR+WJH8EfCtRRPJrIuaL2N+Iegw/3AxHgrkLjtSz/ttplyfOALIDvJmEH5IEOSdC/iHmaM6jgAwGeA8eoGmmPQjx1
    RHPyK/+i6gkoc0cy9IG+10reeHSMwlfK74PI5tKcU89douywA6otj6RrM8ezLpG66gngAqchQvD7flXqO1BJCh+5FkmxXL
    l5oxAJ0G8Nn4Ii/GCZjdXNDTE9EQmvbb83W3HSYkUPI1e28b6Z38pwEJmaJSsEDQCKTSG+MHKRVH3QPSq3dy6Mw+Q6MDUG
    w/fFSSX4yT1RasnE/0Pl9ZRLuu5gyPHca/p/5W89uJrGj8lSDZ5osVq8iUp7OLeprop3zO9R6ZOG7zzNn80bQjuoRgbjVT
    rjrgR")

def sum5 : Subtotal samples :=
  subtotal (rows_ok samples planB39 orders5)
    (eval% Pages.write (rows samples planB39 orders5)) (by decide +kernel)

/-- `shell × tri² × bin⁴` with 625 instructions. -/
def planA63 : Layout :=
  ⟨7, 0x7f00000000000000000000004b, false, layoutsA[63]!, by decide +kernel⟩

def orders6 : List Row :=
  readRows 123 1 (eval% numbers 137 "
    AkMGsepd11MxBZM6OnnHnj8gdfuTx/Zw908Os+jo5vx02gAHO8FgJzHa2MTLUWKKHC8LNKQZhD5fj3d1+34/TEsVEs/qCA
    AJkXQkmG2eonf/nhtNCvFTRwuIKFEfQkZBp9BfPUdsZ0S/p5zKzdtg6zZn9yZrd2Cd9Tzo8mfAmtHICNc1+9KGNZG9Jax6
    /Z8+pY+qao80cIt")

def sum6 : Subtotal samples :=
  subtotal (rows_ok samples planA63 orders6)
    (eval% Pages.write (rows samples planA63 orders6)) (by decide +kernel)

/-- `bin¹³ × tri × shell × bin⁴` with 558 instructions. -/
def planB29 : Layout :=
  ⟨19, 0x7ffff0000000000000c8000000000, false, layoutsB[29]!, by decide +kernel⟩

def orders7 : List Row :=
  readRows 176 1 (eval% numbers 418 "
    AHPbQ3EL13A+SWoNQpi3+h1CO83pZN10gCFob97BMi7ekhMEk7GMuCYA+xg2Pp7ZpozDsOeRIGxFgf25XLgiiAAJuSBD2i
    tTJ6edsE0t68H4qmeQQzBiw/kmkO3o85Xt8QGw5NztmpjNRH8p+gGRJYyo/gk7j7pjTeMZDkDd347CUQbg1W6hEYL20Fq+
    FIG5Hw6drjQtZSxA5LoRiBDp069C4WdLhzr/IF7wWwSk2H1SaFGbLz+nsG7f2zUOoZi5pIct6Ik7PQtRS9MbIfbdzlzSYn
    jb18IQj3C39OcCPJmU1qrHH9KW449/AwrHCEO3foxL2Cwg8eQS3PqUtbgtbemCGI3sSjP0nIYE7ZPnmdO7Ogi/qomdlPQs
    CJVe3phbeMSimVEFTIaBx6yxrRQC8WaZCzAaLh3dWImGvs1//Mm9fqMGjJ8sTPJ/oMTD4AVNt9926XP6h+/thR0My3ZS1x
    SX1Pe0s")

def sum7 : Subtotal samples :=
  subtotal (rows_ok samples planB29 orders7)
    (eval% Pages.write (rows samples planB29 orders7)) (by decide +kernel)

def total : Subtotal samples :=
  (((PartA11.total.add sum0).add (sum1.add sum2)).add
    ((sum3.add sum4).add (sum5.add (sum6.add sum7))))

end PartA12
end Shannon.Flower.Wide.Certificate
