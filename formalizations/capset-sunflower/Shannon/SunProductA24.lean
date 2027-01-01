module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA23
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA23

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A24 -/

namespace PartA24

/-- `shell × tri³ × bin¹⁶` with 2,873 instructions. -/
def planA34 : Layout :=
  ⟨20, 0xfffff00000000000000000000024b, false, layoutsA[34]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 968 1 (eval% numbers 1120 "
    AAjJgNYa7FTmVPMOe7erFoGPfgVITHm6614W4wtbB7MGfWmS0zTHj2XFNcWHkzwQk++NJOZNXGb9IRXYQFehQX5u+ss6y0
    et2mkhylRBAR1f3t9UYS/ivYKGBQ/5nBjAG7KIUZn9uFCeiSN4pDBGdmRYUKozHMqeMNKVCYZSG72r+vJ75wiXutUgh2Ed
    Ojuq30g0NuotnZo/Bjx+i9g7LOnx5eNiwmEA13HjPXyQTcY3ZSJ9U2Zx4ZqMZy6Pc6b88RkS/VA1NPi6nFWwKX/xMAyTOH
    tqB5rygVBJxzpecHFi14Q8xJ8AFN8+RmyGs03xt77azAO7nGmwEM61tc20UO7k34z+gVWX1GryJa+977rtgQsM28lDmvme
    ZpPwsV0ijdhbucKa5c2SeY9hEeGMvxEGMYCc31nczMVfk7XGp2ZL7/2KjWOVUbHwuWgHIoLhuafaRvxLKL9W6bvrqtFG3v
    YOpJxdBy8BjsF9XZGGxYybAOD3ftpPhtoi1I0whW7onETcaxFWd8dwCGi29XHx8dgEQJzWgacHSQmvl4U9jb3pDNj8xrP/
    jprl3efCJFL2ao9aR4lFxsjuh0jd97/bjsZ9vAp4UuUcUHKz8U42NQfHBZxdVsD8bAi5BeaKVkpAQfyOlqhHtMELv88s0+
    ROBxoSGrFrOVuNNr0X7Tf9qhm1wEGXg0OpyQ0ALz+xIy1Hc/E7lJkD1niprRtpowVpKIAHzjpJ1RDriXUq5sCyDhHrZN1/
    JvsSu3YoDhYFN2vLnNsfCH7RQQgxt1Kz4AV56F07HWdNRmX4fhb3z+S+YOxdycU9WwsBy7LQkDsYYM/ysqj4LoEg0uTGqw
    odlFNoV6d+bk+3/QhRpzF+s/Ygv2Jv2m5ILOerIKLLb6v8U8elkTYPy/J7aB22t6gTFYvN5tVUp+lBfJVSDVRFSukSEPpQ
    6sVjRvCVOA8RLFRUNI9E4ISK+b9JFTtW/4tv39Z1e/0OYl28sliT+erFOT0hC8V3gDY16qJ4U4Y/2WVI0WVFPikPD4+0kU
    hOWkUjKZ0XraU7X6dV/SHxv2OiDr6jiK82t1b5zXKXEn9KbnkQst+Qkb28Ev/2djkZEsMOnBjnwwnF3rYWXU4n4woiLzDC
    cJjNnagE5GUHX/rVU048GAimk3zab19LK8G99VG9gODwEyIJgtxm9AcI2JG1f4l65WKeKApj1FAhKDAV9IAXM4FCbks/kq
    ICvHbiaEc+ipISjuQpsKpEj0ZQMzuJ2sq1u/+k85FMnavcsEKKmqggKPi9iU9/DFayJ9wxEYEaUekde+XJAeTSyGo0qlmN
    q8fkux+8km2U7QvCe3R2MYXSI+CKmqtd4xumY548TBCavBV7eVe8faYXBLE+Mhr9cFOrFMUFac91mSQ3y6JuJJsx7fV5/g
    SUKSdyzX25q1VnHrIY28HOzGzFbLSatycQtI+DMkUpJGoUyCESQ7Mod+4wpqZy7VBA2d1iCZU1V7hzb+Cb3UA2UrOz2Ne7
    vSArcr0chngdk7C56UFnpbj8HHn1lnPxV/+L5GSEQU1Y4WmWrSIQfdyKx2G25fFx+tN7L66JPVRG5ohtoO7hYqGxpJn+LV
    /9hNZUbIgXfxQcxI4Fagt+6Zq7DZ+hjqVP2rXmcoum/4XqnHYyFhGXDNyKpUpbkzGbH798FknN80oy2DTqNngvURIJoggP
    c3c03N7kqVTYORHUayE+5z6ti6D9kYVAbj3W8xkXbHsDZG2")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planA34 orders0)
    (eval% Pages.write (rows samples planA34 orders0)) (by decide +kernel)

/-- `bin¹⁴ × tri³ × shell × bin⁵ × corner × bin³` with 2,452 instructions. -/
def planA35 : Layout :=
  ⟨27, 0x3ffff000000400019240000000000, false, layoutsA[35]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 725 1 (eval% numbers 1071 "
    HyMTIO74fxDt3NVdM4xw1FvR0awPvakkVsL2uy7ydeTVxcwm3wqQV7dF0C+CcxrH/Qs2b2AQv3NmGFOSDloxIcFYTVUVZ2
    QZg/qF5CwQMG9jm/natsM0DWs1wK/hUcEMCPA5G/vHgEAKbKtsI6LBeIvIaAdul4ogzhgD0zfljNVFTTaf7e9+4i4bTuQV
    /IxLQ6hFGCpokfLrVPABe1qdIWI12xWP7QsHfIePqf/1Cwfu7fpUH5ejOgFx2N9tUu3u9aJiw1D7OPpzAeF5bfvXrZJRAY
    xaI6q3WpJHmGZQENj8gXCvJHSKUBkj/ua3xHvTb09U042RU8cBY3uIu/qz80ozu85IcbX6+nn6EF47/MUi8fJ2nOt5DFZV
    S/CdgAtVrlH+KyiPU0zc+Jta+NaviVfX47Py+YJStzSY3CyW/nWmBEndvm892hxZ86ih24crNOkzoWBBtOV7nr4pulWXiZ
    iSoXyRLoZ+hh1IVGnKxLcJHLtd7PKkd+f59w2IX71SdbH2sUbc9jA2NW92kBVobyjEWM8/OSHb4Og8s320FL8oDN0+FvPG
    hsN916m8pUO2BH67ZyRks70O6rA26E5+RN6dHftYyJdUT6zoZqqmfWZBL8aDOAGsCIlTOknTW2eVqE6J3jXOZz1JS2mml8
    I9oN1VrcS8QFAiiV6brm0EX2gbUqXS/JA0SvGIgDjemFzrL+o6N+XuaBh3XudlO8TNCcu40fjRknTl61AqKIOcm0wAKgXa
    JZzWFqwLTwPSBrWVh6xweGI6x1c3JvOIhjY9JV7V1Y4/irUH8ZgUHG+81K7Y41SEGZIeF4a5qr8xW/2KVbqxQHHS+MPcaY
    wPK3L3G7ncLgVqA5/E9Ihx6bDEwY71GiSuBV8cBgnty9WzQ+ErVsEDKMTHn7pQsPHSG8HIopkELQaNuhJFbZUyCHxeSXY/
    VLDZW7p2KaN71nqhsbZvZI1ITS6tdUoImGOl5Ks1Eut/LrzFrZ+3Ag+wZvEfwWn6ZldYRpjKCJggoB+UAK7dWinYQPcOUv
    Yo2Pw8holPfyAAlbP0srxw3UvJPhIBOe/wIQMO8JI6nbwjjWp1GOEwR9Lgv72dTHd36W8Kd20Ta2xvfDwzml2b29iQ9gZ1
    T9bIcQZAhYOhWWuua3m1hbasnaLdLP3VeDnRx72dE5gduCobX7/glCFXCBpTiiJDc2OuncF7I4kX4n2Uzy6iPlvANt9Pm7
    wyjQsT5ntgRNTCC29kDu+49OdvFQd7YFuZKZGvz2xy9YBYs3200sviWErkVgm6lh48L8v/A2ezk9QcqAR+nB7K9WReYe4x
    Myjz7AjkiTN+CZqTQF3jPf6B5ODRC1+azlPdVxUPWcUrDwdutPLgkdfoNpsrCMDzedziVGz8WWsecK+VBadJ1htXJ0OoNF
    EUsh4//cDpuiI3SccZUV6OcjQhmM7CILkHiJU6vZbK9ohR7lqxLxb15KyIl9gdstI1IGKQPrSc3ScmXy1bYGh39rTymml6
    vVuDaGZOavBxN/Za5Q9/HJVd+1+wvJwD7H9qWytlBGLnbTA")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA35 orders1)
    (eval% Pages.write (rows samples planA35 orders1)) (by decide +kernel)

/-- `corner × bin⁵` with 67 instructions. -/
def planA52 : Layout :=
  ⟨6, 0x3f000000000000000000000002, false, layoutsA[52]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 24 1 (eval% numbers 50 "
    ALKI4CfH7PYAebC7fFX4FofT5bbDm4vGtN2JWf5Ljk1lxIAEQqGtsKUZcFDhKxF8iQnqW+f3p6r0g9lGnls")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA52 orders2)
    (eval% Pages.write (rows samples planA52 orders2)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA23.total.add sum0).add (sum1.add sum2))

end PartA24
end Shannon.Flower.Wide.Certificate
