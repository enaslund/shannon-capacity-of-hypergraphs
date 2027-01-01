module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA20
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA20

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A21 -/

namespace PartA21

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁴` with 2,641 instructions. -/
def planB7 : Layout :=
  ⟨30, 0x3fffffff000010000649000000000000, false, layoutsB[7]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 830 1 (eval% numbers 1129 "
    HGRJQfY9osAmJ/qEUujwg2hR48FkZ1Nq6lL0hN04saB3tSFwkPUJB2jmUcRlR+4ei9nXyajmPp4dcefef5hvJFvQdMrYwb
    EuisKfbMCI7FNBg0f6xSHjZdE13BUNvpiEAPPPpPNpNrb3GLqRrnHKb2THICafXoHyaC+XNDQKmP3ZZv+6n9O0LZt+Y3zK
    bdUEKOVA0udWT1R0cH+LJXlOAcsMLZy2Sumz2FLW8OLArHi/jvTJtkipq9e2jVtwBUpqwVGeGpk7hUy8J2Dzm545qj+CZ7
    kPSBO+gaW+tIy+9Pg9JhAtjdKlt1L25k3C8ZuW8kQKdcwkfZt3vKJTtLpCU2Dtsv2bGr2jLW9n2B/P2p4CqHbRR+tADzlY
    jJqeW8nrzpWkBqrpJX1jZbdMHXTMWMzO/i2iX71y9lhT37k9eKKxLTAIXZx4lH5FokHnU+NBw3VgRx7DEzmEMn1OY2OfPz
    hHH1JuaIJwR3SWcGSl2TEgvnPUBkBTg8Bk+wkLylnN7kMkAl+72FEBpedpw1O87gZ1357Rj1TkcAJ9qOiUvM3/JVR0CYPO
    0XaRfNjXn7g6sd0Rf8TVGHWYTTI/QXn7xDV3ZRtyOkY1L9sd8sgfTvGsOfsvH96iKYH5OWM2m+pJyfSBKCAUl/N37KO+m0
    wjotgbPkYpGHcjp2ZOb4sc47o/tDFc3B60xuo5TuEr7QPmdMrajxhkNKwh6fQL6umc8yoZ5MJ8kWtwyzekh88R74WxJW19
    wT9WwK30jzPn4L8ywYJLSEk7FDLufAoYWdEZoiq3OwrhCaZC43FY+jDn7P3wTRaf4vVeewje8bcMcpwFtNcYbx9qlvNHSD
    hdsNnoMwg3U+JtnMDK2oz5PD7xHd/auBqbdfPRGSqsqJZ2BqCQphpqkat4qqzAzzu1cO99nzzM8IYl2B07P7T8L/kk4/9S
    Na2GprRlbcVtrt4n+63UBp0KCtVrXLrKaAzNc4E51rP/LY9FO6uzcTvYgdo1AMmtlgl/JJFu1OEFDFwVDo1PGlso5vYkyV
    8FuFguKnc0y6v06ddMpMfG1dITbnljOsFrO3fooWMaBpKVyGM03gcgVIRWdvRv6kZJ4rwR1Zp1qLVdaauugf/HZHp0wbXY
    G33yhkGKb1F8vapT+WDat3X5b43lXHY2S0G5ue15PULQ7ZS2XnD8kBjeA7aJV/ryh1WjBCvQhvrmSl6QJ+fm+3HevmUAgq
    tW+NiYn7NIXFy4rxmJn05Np0WQzRqeWvyUaWERDBOXGBN4U9XNw7zxBJuHvwIKWC0JVbJSy4GJxEHCmTovcVz6bc/i6GLr
    UUIPuVUSt2F63OaA+s1StoQqGZTUaJDsL1+jnLGyGbMG9KnjWCmZj1JU5bpTt9I3CIk1Xxiuhux0oWvvmDPsccOfSPWrx+
    1Uk/EYaMvRFQ18/xTrff7SPTeLSTzrtAlXpk570CgGiZnGR/5QYpujRqjf8QeL+xC6gplww0DO/ad4cItd7TYaaxZ5F2ru
    tZDOZnZY2TXYIEPPTYq+vsessn35JFlm5qzXw+iJvFGlv42DHYoF2kUiGKg2XfU2hTHMNvVUk8nmdBoY/YVSJHddAaKMxb
    eo/nAbJCgZOd/bU/dWZ9qAgYeGGBLtyPJ1yQSZaCBD4OmKJOcZ43q/lNz6nOYfa5xM2PEGNtF")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB7 orders0)
    (eval% Pages.write (rows samples planB7 orders0)) (by decide +kernel)

/-- `bin²² × tri² × shell × bin⁴` with 2,377 instructions. -/
def planB33 : Layout :=
  ⟨29, 0x1fffffff000003240000000000000000, false, layoutsB[33]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 844 1 (eval% numbers 919 "
    ADHLo9JtGHZqlDSXVNkHpxSQqnGf2mtNvKy0D3EU/XVZITWLbyFukiSiDCKQMV8po8G1eOsnNi3MtAOWAs+DgrRfujlO57
    kCBXIAwYaVgJxLuINdKSofgxDFBawbDQ9gAVwWjad6NOr8MXCRUim3mcMEwzGKHLVYGBLaNxuI+0ZNumc9TZnMws83RAOw
    XMrUsknkyNh/+cPrxUtv5KXOCaL4WZKrwvXxsJeFGC59QStFneR1rQXcgcRkp+yZM1Q5TQmNadxEtlSNqjPB0pUuDp3nq0
    WejPK+7k/7mmH4NDfkyslqpLa71zJuqfprdKHgJZBx8FmQHG4QLNjDh31/3yr49nHSNb4d3WJch8PcM0qwkSEHDh8gY2Ww
    qQ/aqJiJcFSDzqwymHLm4YTTK+uxvTKjFhz9vHjaU9WPYXu3iRq5Vy2VF2dAgpUxc08eTLYnwRYRCWGEryUXfuZ17TygAA
    AAkbpjq1naF3hK/traYuv1wGMUdZVaIZcUKgoPt2MuzD+f0ZnHJdkBca/Anla9+cMbLzxrn2uMjO5IWO8zULrPGNwp9ObF
    W4rv1+o/F5y3r4sbFdyJ62i/yxxuOTAlGjCnp/NA5ANgevFvkVzR/VoJ7v+941bSSacbmWpoBD3zUFGHu6HDM76/himCyP
    39JioIzqU1MdgOk2AENYldOzXxlZPO+/bCTvvchGluZZTEkZrQe7C1s/vJroEaJYJrkljZIPvvsC05Ygn02G+gClxxohpK
    votgFk84/pbHFmBa//ZOK4J4MOtwvDJpEKc0gl7MygU1bfBqBqkv4iS+Dblv8+KjUsU8BWiB49l7Zo0xSBWlOoH28sHVfl
    3v1RzH9OkK2jBAbTbc7c0/xwOm9G+kfm3jpE/VBUsKcgoL80QsjFs3OKQwkxjL3NwDa7WuhU8Fv/eS3B6nf9WleYriz4Sz
    rx7ASItcgbVh057wyIHhGACYZMTxu0DvGLOXHN3b5DOaQlcw23eSvRXk/3cpKqdSx7a41q2H9uqE/wf/iMVd2hxUzUw374
    2828PT8gUMVAEoVJusVXOsT0NiIsN7wuK+WFonAXQkolkG73Xp+p7kDgjSS7IwTuJLdW7IEDtEIN+Zruw9nQUp3KRXRXNK
    plV3jGWygyOSNL0HX2ep1GFI2rgSaK3WnJi/XNf+jPwRxGeJZsirMsFrm/QYxrIMa0X1hrN61y2Y0Wji4W6m7x0MlTTws7
    2DY4lJ6GQEtPIFCaR6qr4LThSVTyBPNsHB51Zz6EbjnbZhCtSTQgui9Sa18stHQ07WqAcnjhBtp3sL1cmK6YwSeW2yexuf
    OjqsQsJQ0Fv7UpheVGv4O4t4jrmVQktDBNOdEqOLvxonDcTLhaGRtbkqIqVpTIY")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB33 orders1)
    (eval% Pages.write (rows samples planB33 orders1)) (by decide +kernel)

/-- `tri × bin¹¹ × corner` with 286 instructions. -/
def planA61 : Layout :=
  ⟨13, 0x1fff000000000000002000000001, false, layoutsA[61]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 62 4 (eval% numbers 500 "
    AHVAwyzTYaCUc4WhuQz9iE8IEDLv5GPewqWIEt15g697CiKvWk2uqhYHOVTxRZTz7CsJcFuiN37YXHQO+dqVMXvxWVzW29
    Z4kWoEnWeE0KzC0j3JqIagV0/YTpFNHYrJREEBpXpmQo2AnaDnwjIanwHWWLLEasdcBYbGv1nofZBDaCWliCApfQpDfxry
    B++aw+HHRz6twOJIJ4UojQ56RWpkX/fMivZPcvlJz7q1ZD6WT0E3wvv5T/jz0uBfOdJe9atoNioQQyizdnSwaDiIhVpIUc
    eZy3kX3CnL452ei8XrbbYZtWyCkbTBdFS+ZCjS7gxepMBX+af0ztbHNEbagdVdjDNzq3oU0bjouRsFhN2+qhLxTRaNw9R7
    MfyfEjrEfiKSM6pXPWuNDMfdseR9Ee5PAsbEnD4v6UEwZ6YSJcUR8Lj/96wMoDOhyY9nX8ZZs1X+iQ+NZCqbMCFyJmE4Jp
    03nFic4mT6MywWY3ueb043sqIK8euaOSmwXwzlLR3i3LzzzUU7OL7UNa542SHT5Lkr3K5OOraUaRb5rRAmP+d3cXN6IwP9
    7S+yUPezsPjIplts2/mLLrNENaNvaAFG6MITY3sYfi2Ywhg5dkSxdGpd1Ca+VOluFAawiMyPtJgtyPiX2h/J8AkMQovqGu
    CF3gwL3UX")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA61 orders2)
    (eval% Pages.write (rows samples planA61 orders2)) (by decide +kernel)

/-- `corner × bin⁵ × corner` with 83 instructions. -/
def planA72 : Layout :=
  ⟨7, 0x7f000000000000000000080002, false, layoutsA[72]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 20 1 (eval% numbers 59 "
    AA4QDfQSSIcad9z9Qy6rVHUyrIk8nij25nzb1YUWhyck2SMMn3nx+AG84ZI/sTQe6vA0wUggeIBUw4ZbLCzpS")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA72 orders3)
    (eval% Pages.write (rows samples planA72 orders3)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA20.total.add sum0).add (sum1.add (sum2.add sum3)))

end PartA21
end Shannon.Flower.Wide.Certificate
