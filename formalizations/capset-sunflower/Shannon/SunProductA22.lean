module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA21
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA21

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A22 -/

namespace PartA22

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner` with 3,140 instructions. -/
def planA69 : Layout :=
  ⟨26, 0x3ffffff000010000649000000000000, false, layoutsA[69]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1121 1 (eval% numbers 1366 "
    AH6Y0VmLkfUgzSVQSvWEPV1GAJtqbvqxpq9p8UDzg59NORlUIEzPYGD6Vx1IsMSCo5cw71sZgieOg0VPthkAzEjh5ro5qO
    TOLeFOI7xcKv2Erk8NFtkaV0rR2CAMoTGqqPvVONaIjRKB32evBSlErm9uhsCT/OVB3o+xZFRMoBdmzFcijrmE/0dVyzn/
    gec9G3wqkV1yiM+Bp+/tPC2pUfJkpXt3afO6OolarAQ0OwBhQUU2teQak313nhjG8nxB4Ns9a0p/ujE9tdTiCsSjpzzhXw
    6WcBH0rhH5L/jBLD9UedMGm7HNpEJKm+MB9n2/2/Jo81jHz7rVvBSYcaI6211FHbLM5uV/GfVGhmQN4U/38wPgdIjnG3sE
    XzwFX+2+ZvIEoTgoK8CtiQo1u7wuyn+qI0OBwQJcNahSk63IMF3O0if6xYED91reY9UEDFHG5OZuoGpXdYlGg6X24qw3/a
    fKo9rMbJUQ2WR+hrmWxn8HCXKB94Llu1WGvHY+XWtRJBg8kp+Pfd+w59vMxgrhvFj0s/4Y67SqVDU4H7dIC9T94MVXQzfp
    6kk5QNK9LYNVZkgaqr0BFaG8g+UwPdtLFr5QydYAywXrbeSJtR/JJ5VuYnMn7eR2ZZXZ5CGMvzwYLOQL+4UaMBtDPHgQOD
    GL+2X/nwS2CJTYaHvBTGcVzRhuOJ6mv3OW/QnKtUymPdeY+f6kFm34HoLdZ41EFYV7Qq4mrVTDWiLOHHI2yoV5MsDWhHR7
    udN6/M0Rm2m9SveNULBFOxHyBAYD7R1C1KZ44+EePwokK6sY6p8YXKiHUBENXBzwDRNWpNnZV328d7r8EcZzqF47d5ilpw
    qGZl+Mw6j42za6u0LyjNeVviiJ5c+tQx6BL9Ckvg3eD92unkSmuFU+yRbJX7Shhpj/n+4CJ5QDuk2mNH/5UrHBWBVDfpk1
    YLgn34j3scPGZWVOAfx/8AVLGraEvIFXX4w/kKKK8AOyEsDmTMgyHmVBr84p1rozwbUdMIWCX+QlE/VqakN4GQI3hxbyAr
    DY2V4DoH9FBXkcqth6Q+qplJC+DyD3T9bJbF7H3/vcpdQTBdIGR9W4oO2PYVq8Zw0Te1/WhLXVuxFPu+S6tQtF/tgouQSL
    /p9zqub7MYVlC2oMt7z84qe9mFNudyApVGl/LOeULO2kzb9pFkOd8evhsHhkETS1B4SMcz9pdHVRZMEdB74DKTdWTdcPZV
    Vdsk/hbwJQAEVvp5kxRXqX5CCCyWJEwPtaPOK65dZijg9TqtjYQot/4ke2L4AQQL4ROgk90yqNYRd9QziZERmI7EG3OG73
    GyqZT5QNIfcP5wflZ9C5js9xzBNTmNX5KTUqmZfS6iSXGBK9AuSn8gjGinqLi4GW56R/YhaItuoLF0KGaLSDA9+1iKBraP
    J1eY4IBhWATIVVA5AwEplshGFrF4e3SPFplx0fNgOpwCinabcimmEhM3NWr4YU7IaKQnhJNDNYPMruR6w7+G/8zDy7Cdbv
    2M5lMtnMj5vrAEYBftpMbq2bcvlEVWKXDx++i+SEkHdmFAx5ABAhXMf7FFd5oypcbiIsSo1SdZuB8Yro26tfP4B+3NkdTU
    CGgsoJeqNK1He1Is66syh6fVet1rnVfFLA7LMQT8BpqAbRHnoMqurkIxSGYUxepPU/MH59P5EDY2Hz692QmaIBb1c6VYf0
    4fT6fimtZDfQx02x75scKHTj18XrvPJkLFv4PN35AJPnMCvXYtDcBg7/y959dXZtn+QY18e7rEW6etzpSV4DRERBG8g2Lb
    grPE95m5ltruMzFq2MkwT1INX7G8q6Uw6PYEA297tomXnPgQpKlEjyJ0lvL4n82++068MggHfxClFKibBPRItiu+lbbgdp
    hU3oalL3BLy+7hbI3Ep0L1hOgzZ4oD0hr09eA9FfSsBJDKEzL5sgVulbKBEP5ae0wGhYNAMdhgj2dU84/FaBrvspAPTxeo
    l8I+gVbCpFVBcJgQ5jgdvzbhILQBICeVpirz1rh1ahTUX+J0A4Sf36mvbL0kBA0uAI74iC2iq1wb2sQ0Cv+M7Da43q8k27
    WhC4uP2Vqwaal9OVc19xOxiKx2OCxsYDDELhCnzodKs+NjOpsAt4YXdf+Gu/relwZHwPPIPGYbD7nOlKUD30tpd+C18ox")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planA69 orders0)
    (eval% Pages.write (rows samples planA69 orders0)) (by decide +kernel)

/-- `shell × tri³ × bin¹⁶` with 2,118 instructions. -/
def planA66 : Layout :=
  ⟨20, 0xfffff00000000000000000000024b, false, layoutsA[66]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 783 1 (eval% numbers 1012 "
    ARBN1ZdWf1SySUCfWAkxUdUHZNK3GsCWTLLoJVGzbNcdv41/olmWiFf0SnHPo/Uj/B9x0UU1W1zVkb/tgXGLD3myf3X0Dy
    WAAe0vjFEwCXEP/NBMdBHKtAQCtsR14gtZPEnFHtMxE7I9ud1HCKoKTj3I5TqcE/WofCY4Xo119NVPPE/WkNDqy6gRvjDM
    s8cKjm0+qopw2EuvDKHWYORmvTHYPV7ScQnvw6gDUvPrk8Xu86Gk6IHuZAW2nCZVzqo6qjAAHziAIi6B8Fn62Q34TzDMom
    xINnUyaCia8An/Wed6loK3vAj8T7FW3VY5ZA+Kqyz+NSO6YphMEqAL6R3G0h0WbMNfMfgkw+AFg+m+kcgv53TAvRMMdRt3
    1pA5+UvKdCTb17yneKDnzoCRJs/MDayk4IgJ9IKstz6svB1P91LRfFS6q+4KSg9inw54e097l5JB4o5HO8VftYCOaU9PPx
    u/Hi5jPH9YxqwMasmFoeAP8xySNvB5zO3I5X3IOMJCyc3Pp0QLEzDb0wAHAYutloAIpV87dYU2u0YZSKOqDlRjhUP952LW
    zyLUj8b0Wm0pgfs1+WpRGcNkukeYS5CzT5lnTCjBDRbF+wNQt+mX3+U+M/lKRLMmkRSfTNnCOwoZi4AMfmI6y5vC9MEfuz
    n7IkqpTa6IBd00hbhqPBVYYvkwl3yNgCv61cSeg3uNSMkfLxIcy715z1eT8hh4GYDGXiD/KSsZyDwRSIXQ4tN7+9mTfywP
    fdMoM1ZVakOBb6M9m2DXKHKX9+QhjB2cwYWjJYDPbHkWPzW6/0S8557aukXJ5LeclMA05XvGZ6w8eB94nPAex/01MCF5c9
    EnmBjw3vzZRpJ1Rp+VgVwYw7pJsLVV5jV9Pen8y78Q8MGNXE07VrqJFxYvU/qviAeJNs25OiLVYo7pMOF3GtyNVhHY++Rp
    x760HG21eIPDfwP6Z3DofmIM2Aj7+8uNwdoEWkf3rXk4ME8JkQizpbjS2O1UBiQZLBCpq5TBIUp59nEzEuIbE9Yd6Vq0cW
    BuMLtL46wWE8WoXKIa3scA39N781QjCO0a4seURax5Pfou9gPLt/xXbAWRf/cWGLPv56cUHf15W27VDyBElk4S2UKwwIir
    MFkixi26edC+jndLWDLpiBOHfUU77JUx6kPNZGMHE4eLrmkCF6LjlopWt9xfPa4E3j/lK9p4tlPoD2gjQ9YXznthq//L7j
    nNgTB3sBI3907Ga9HDNwvJICJnHqU2fMtoWq3fOVCUyd5Bq4PEef/XDZqLhkwxqA2EagDcAAw1OAznVsBWVZyKX8M1rQgv
    obPO2/XVnzTTJtGKBZuwEsfr8Rz90JBgw2QPyspZueQIg8iS+K6PA0ARzzqiAAXqZBUKcY2Ly7OhwxXZvPaGO7ugurvKRV
    kB3HP2onPwUHarDMxH06GxmQS5fjPVppVkXYLRkmaiiUXtVLwmIKl6Qmfjxl0A9XqLFsY2H6NTndi4Q2rWT4C2F2x8KSAR
    RqQ5uYXmvzlW31ttL7inhwhwZfEHgvO")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA66 orders1)
    (eval% Pages.write (rows samples planA66 orders1)) (by decide +kernel)

/-- `tri × bin⁸` with 113 instructions. -/
def planA56 : Layout :=
  ⟨9, 0x1ff000000000000000000000001, true, layoutsA[56]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 35 7 (eval% numbers 459 "
    ARFc4OfcRFgexzza5yWDhDWB1IpyUZqIZBYCCpCWq0zlG6TObrs1Hal/Ld6xVuhReiBJt5pIiCm7ugInAAwbaWMh7iyrtX
    sXp8+rkvR9RuhcjjleqZQqXdbYV7rNW7oNVCw+js+UCadGLqLMvExzTp1dtj+ac273ctQjqSLkOonjsby4QusOcNUKAxkV
    wvFadjFwuvIHpk9gRtOoh39XYuC8wNOAD9oKcCuOMrKeMtb/jUJMyY1/3/C9XuGGPX3pjMaz5E1fKKnyMfAbKjLl1vkhl9
    yLUboIVRakbX99kLV538s+U5JfIY/JdBtkgZxn+9QmfQVhFrKKjdAC91L4jNZPLpKHhzrrRcSzEVlPerMBxgdEEdgiQx9I
    GjjMvJVMHBu+DqVVy+nEbj4wTLCSAQwyAYcJHKqBRV3JRPIVmQu9wG7vt0Wc9N6iwygbrNWQKpDTaSgMeC/JAUgNH9Gmop
    v5gkwAt9JmQs0iIV7VBqnbywj41slvslWYRVTaQduSPNKCs0DoRADI4yXJTm8z4rYFU9LX4aIKAYH4jTHGusYb+gDGP8V1
    90phmvaFTIUEhX5fvBCYA5lY0jvaqww/yEi")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA56 orders2)
    (eval% Pages.write (rows samples planA56 orders2)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA21.total.add sum0).add (sum1.add sum2))

end PartA22
end Shannon.Flower.Wide.Certificate
