module

public import Shannon.AxialSections
import Mathlib.Tactic.Eval
meta import Shannon.AxialSections

@[expose] public section

/-!
# Signed comparisons and slope estimates
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

namespace Shannon.Axial.Certificate

/- The same set of signed comparisons applies at many outside lengths.
In each average row the final argument is the number of retained terms. -/
def test1 : Wave.Test :=
  ⟨⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 16, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 49, .bit 47, .bit 121, .bit 106, .bit 102, .unit, .unit,
        .unit, .unit],
       (eval% History.signed 589 "
    AAVAAADgABwMAJ3xgCZvWovbC53T6BI00LP5C0NTNWSp6wxmRNclZuBV+Qc11AsBCyFrojam7R/41g3OKT15I2ttpshUj3
    +nOGhqkzTxj3BPF08b2haFwPGZri+EkA9kaPXDog+OdYmQkudT/EB7USHrG2vWmPcCvrtPFxPCs1IHQTWDfd9InKP7X6cI
    LmMx1evgS/z0qDrfgMHSDW0oOefFzaUcPgjCRqDJWdt6c6WEPXdB/E7Uzdy77Uc4aqIga86BJFxbm3L6Qa7Rai6JbDu4xB
    LQqt0uLgatNrkPRA0P0yDV4AC5OwK7DkJk9EAHBsCM2b2CtK1KDCi/R+pyK448zpaUKDCCIq9dteMTs3vou5tls1MAvFI+
    eZav8gO+FFpjQmOh44u0+Gsn5wIAV+Es7b0YBippcHPHFNlRLgwrYmq//NgKYQ9IcDt2wzCfa8eUeFP0FcFqHGF9yBuFX9
    /gPK8vHty9bIBXEL2Gdj9nzkO5Dm9VfDF6/YhHtVMrkWpVcyHbkofKYlIinH7TjTtvBvZgh2pZ5QSAhl/YhK7mC2i7ZyxH
    4TeDKjaaoYvDnOvThW/a55rEr6G+gNjA3fsNSYomnKxaVnWmS1g8D/w63DmxT9ZwWfOiAG3epC15wBZ3uGlXVUUusbJUhm
    THaUGQEe3kevTI8UWz9Kf19mmzNtZ/WECgIljoAHoBDyJB7ixEEmJyOu1iJcJ+dc85K7JTFyB95VRTK1hIN0dvWhf/IWak
    FQC/QtYtkEw9QEq6HzCVDWL/+I4643lhhfBug4LTtlIyf/xQ+CqW+3DCWDnNjBNAOP9NwkJKFAwBGXFk4sTziKInMicqsg
    ghATggivZL6mD2B0UhCRSP34m+3lfJIZ5YgYgvwARGhPITxWA3ghpRGJU062dKKM9Nxb3d1RXpRRp4Hb4CMAkgNZcwHNp7
    7Na8i45vdecBkV6sRyCP8zw7iua9ncOX5v1tW7c2QmZvVflCRHpVOz43wuqDSpQTvdjh/6oPRHs6EFuHsqRcRNFP5w57ef
    upR7bZaHqnfll18hQlVhqYCBvEjZ3q76w8tWi4xRYRMjFt40D0lFFDDCvHEDHQw/Zo8/AjEvHfFe4VJi9trHyRjeinNf8D
    JP4zM2FKYKToP92OCo/TE2QF4ckCkDXSSDHE6IjHmLpl0yZAk3a69sg/iMdjIuRDsbcD7jQD+v2zK8w4bLXsaQDGuJmRWs
    7BScY1cbWkZfpSZMcmHg3ApAddCdX6Hce5wEhdNB9MBvP1cbdBfJWFe1VZffltyCyraa5/lKNyzUEti1mjm8LURbVKXQzT
    Ds3EnrudUThg98EdXSofmLEWCSUPlUUGce1/Y6xt3Rqc8hTh5Np2Ll1WdJBrBybVEIAUijx+W2m5xFqEHa2dzX3Nwfr6+R
    FiJV1DYLfVr9KCcTRTGOGjYzAnl8hVPhUy+s+Nv1iiisSCSpA/5+yxS96qB8XdHqGoMJnXWv9bEpWve3/Yn/V7Hd4SNuSf
    xmHCID7rihnzecWiX5GfqF6evrMnJBWjF3zrdLKVMyRAYHH6nH92fOiRQluxTqAy2WqCaQY8d6fgEX4wETE/sRbqwbZfCE
    U0hxMU/yHFA7GKYyAoaeWGK7gJXg6wMuI8fRmNGoKJyCWo6JCeuOtThKfAWNy6w+BATxj5N1ebCTY0PAQFdlD/rBUI5ApQ
    iQWDg/6o4n/PjRBYlpYloly2YUpQOIA4taVY1zRyqGtf2PILxiKJJKG+Ic/gNCjDCRKgp7bykYOy5LPOhTmH9K6RMmEYaT
    5w1GM0nwSstU8q5/qIzNa4waWOE2cEc7ZyYTA+wfdjUFnoAtH4l/dBMzs3/YKLI7exGPbpg"),
       ⟨288, 265, 64, [67, 67, 268, 268, 268, 67, 291]⟩⟩,
      ⟨[.bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5,
        .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 21, .bit 22,
        .bit 27, .bit 26, .bit 22, .bit 25, .bit 25, .bit 26, .bit 65,
        .bit 64, .bit 60, .bit 58, .bit 111, .bit 113, .unit, .unit,
        .unit, .unit],
       (eval% History.signed 380 "
    AmAAIAAEAAAKAaQsVtThH0SijQROLM42LYx2XDMDPhVHm6YGqP/NyRojzNECvp5nCOhM8Af2UhWLaIm2g1sv/kuoKDbJpw
    0uvI7x2PqfJgo27wsidRdcno5VXOb8/hNj8V8kRdyTlQmFXTz8d1qLK/8SdQO1n67IG33ZtgkTqydvJ6Ddvacij2RemYs5
    4CGo/V0wC4HAAJ1kTbWzFpTzqIZuUdgvDp3BUa2lUXtUAUKuUpU10FTMkNfw2oU0J2dKyY2vcUws4NHbmK1c00CPLBdByD
    a6Au6p8zkyBjRFQObl0pmV0TjkFZHvB4wiZ/ZKlt2foGCxFdj4dsikRw2Qz6i9AFJSar5v5lpJTWJsxJ5S6QInkkZObliF
    vWyU8E3X5pelJNga6+22X9L44HN49KvpvZJ+n0Zv7pkods33JySz/hDQAVKHBIo9e+5Zny+F6EbR4fygIamwtIyzpa8PnQ
    gQeWnvdWcXAbIHIXRRSom+XFIHk6IKloqdjuQXW8kLRHusXetegF5ja8zwnE0wxEOelDpr4S1bNV0QkBCS5vCwL2NcLXLW
    J6TWTEViv94vHNOb1RnAjMWkFSLjx/4s9PDMAUMYUMWlDit4kjsMEse6lyf+UP5P/2uAl4eL3lgszUy3lcWBXtfCwLuv5Y
    mtqakOswXt8VjSWqDq+ubRwa6v4WGpqA3V25RyDTTD7JGj3iOMG1gc0VUHnBE9rYGjEo79D+ZMdM0TcAVwiCRzkxFZ3n8x
    V6FQy50rZWV2FvOF+b5QdmC8cmRq9XYNCCRLxUcCkX6Hq7oyaUe7Hlvy5/x4jBHks8EF4qOwqsWUstNB1MnTauSLVffz1+
    UXagF4HAyuZ5yoGbmCprC7rOEmuvKNLuc/6OTwoMMbRUgTUz2jDOrkkuAkavBbR2EJJjfT3+5X6Y5ZF/Z87ecztwxqy1Ur
    wEmJzzewGF5WlA1/aEFF39k9wio3JFMsRQ9HbuhpxZBtlcpvIV45Ron19lRotqh7OtKaRIM8LMxy/PMPT/CGyKU2Jw8L7y
    RGCCbPlrRmUGg3ykkSuT+wZT77N57FJAOfiY+H+hsMXXD5ILqkPncnBP97D0MMgIYcRJPzVBIqO+zG0BKQLYX9RoqxwPcg
    bLxhigvCWLhlfJLGpKi8/QwWN+hucX8H4gRrTqLY8XkC69XER7k13n1weUwbdUq4xlw88RLWA6kyNX2f6khrMdD8b"),
       ⟨288, 269, 11, [14, 14, 272, 272, 272, 14, 291]⟩⟩,
      ⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 18, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 47, .bit 47, .bit 84, .bit 78, .bit 105, .unit, .unit,
        .unit],
       (eval% History.signed 514 "
    LgAAHAADgQAe6ZmShlmPlVvPoPTxt93yaPcoYORcgxp+b6sizYASY+JyANkB7S/5PtPGdJ/wyLcvoylowTVD1OCDa94Tr4
    TAoOcNvSrN/BDJUMS4rl2Uzfb6sNnr3DQG6SVrlI4Y8lg6gVrQbMp+iRhsRx5EKqe2eRX7mTll2xgMR9S/WHuO4YZlrnPs
    PZMg1fygv2nKnazlsHJTvTeY9AqW9CcS3zyTdtgWRrlbGZ8dlppTF9eGkEdXlXNpV8Mx1+9b//qdyNWu5Gf5SGJ0brfrxE
    nRTTgMaaL3vuLbFNvPNlWfsVD9RRJmxJg3KCNKwgVzFs/ULDQx3mF06QNca9ldYAsm5TpEjV50Hp55B/j2ueI62m1pXMV7
    jwyK6tJ/UhQ8oYGvxgTC24+0M796ruFxYaAVE5DFp99fb3bCYK5C7sK93P2+KJORHugvOz4YkQnUbmVtBioG2+yoIheqy1
    YZjS8Tnz+uUeNlpETybuCrccm54zM+CCEsJtT0jYeaRQIE2bIjWIlYc706jUwCNUC9fX1+zsP+vfnjXAhFZaWQe99vRJPC
    my5S8eHn9qWK59PzSMLyN+yBdfDyMmgLfUk+L4P09M4EJ2ZX9LH4g5nRQcOgVPF4/pZV18vclmkBEXVAPoRdg3NO7EvQYI
    d9hHsRrMLGkmZdyCgflmOur1hRja6UOm5ViXS6Erk6R+2rxg1vJwJVdxQGH8i41IalAdwNQyxOa/m6bcC5PFB5Vcwt1yC+
    CpK633ioelOZnQ2qkoo0Yl6+Pq7wXsHdz0vHRc/Vrc6U/FIo2XExuxmRkuMcZFEMMK9OwAVkGVlPDazA+hVV7AnpgYDxsu
    oGaZHQyLzkrtHeLdh9mVKhL9VmxmqP+w1drpH7yYbqr7lOhR4x3CZwvEfQQDptXjWFLB8ICbwX7xeY9KaypspdX3Wd8rTF
    zdlePnrXwLnR52aooNn+tN75Nlnslzb4yY8QX89uPOxJD7s86PwncU8tww7AiCNC9JR7yvU+99+FeOkiGoqYrkAYW8fDlr
    zdiyo0MgGvm22X/P8NaGnaBTPJs2cz0tYhy4Q0/GFY49S78Rg5fzL8DtHEulmSryhHmYS5cyNJUZHs8Ma/8zEBciOCxx5R
    VPHuf4OEZXvFjF2ek7UiROZJNiq08ZIQWq80NMThMTOXzBsd81a60OCbtQ1iwrWvTyfclc004FrSVLtdwOHG1rJxP"),
       ⟨303, 269, 11, [14, 14, 272, 272, 272, 14, 306]⟩⟩,
      ⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 18, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 47, .bit 47, .bit 84, .bit 78, .bit 105, .unit, .unit,
        .unit],
       (eval% History.signed 514 "
    AOAHAAAAAADzwazLuBEo4CgrKUeZ0db4/IyNYu6BR7gJUMd3pBBvm4b9Xv/cTXfHcruqMhLwQGEpqriV/dKkIm8URx1l3W
    tX8DO5xoUS6MhsCxOMQSxIzzGU9PynqSkOMGW57qSkiBnYgmcshsSpESXHCxIo1ctDg8//FJlJNz/BGBOKYxEmVkiQAHMh
    fDdewvIsg9jS1culHxHDWLvstwxFOr7wQzsrPsJy+Kl2CZ60Q8OUNFxN6t1xhgHNJ1Ma9wsOFhixfa8M/+O/5PY3Azl4Ft
    c2ne20J4kD+ZCW5OExPDDWhn9H7Ky7xQmINm5KgWfz9B+wOR0fx4UjNZGDcvGWp8OqUboNx1aKJkUUn4x5+LLtC4saX/wY
    4z2NOS9FItkm3Rfm3V3+drM31rdpNFELxVki41keIhN/wbTAhm9fgCA/U9pUgXi2vKA0eaieNQ0S+02V3NYjerVfeSf0Ht
    fnlGnlJR1lBzYoLuieklb8WwpNVizqbWjQ1wJSXrlPMoHYTjL4F5GCdJeBrHHGR98IVGSKUMT8fBt/q0ML08UUcSLMTAue
    ExNIfG6Tjwt/gBmGLHMAG0vJMNaw7z/aUwrKHX5snzpP0BC9vn8wYG2jCWQAD4f532ATWvAhE+fW3BGciOOlqBhKTOpC3Y
    6LxHKJH99fsaVNhPVpPMuuE9T8DI/q2zWc3ilW2i35gXQ3f/D75YvYIj1JWt2/6RUDmqC3QP3PnRdKKsLnFf4pzAfsI0Y1
    92Vd3fuvlvwLISl25XA940r4UqEj1ljs5QjBv5LKEByc6BUBxO1VonEdl2/UWyAU+CRYTl95kJQHSMMgxAYUELarQ24CTc
    g8bvdgXI+/FEagsyHglPnjNIGLpXYJMDWP3GvUAXSMsAawKhtamgIwIS683OdxC8wzv7W4wdiAC6zq3vXuDtbkwKDYWtsB
    1bA8hQ5fyKhvU5dfA1bytwon0FXN6J7L0TSlgdKHrw5r2ZZTiFDSN2eNzRq+PRB5jNmvx5/bfxqIpPS4Bs09eQw/O+jetV
    29WzAf0ujdEdWKvxmD6rBbmSX1m2XbRj37VZTC8e0/9znFw5hQ3M9kislY3wLRbQn6DSn1gozgJeBPPIVqXBxWf+pSefQK
    8Qkmp2mgtrqQV/U4Afb2PcWYnXA6DacJt"),
       ⟨303, 269, 11, [14, 14, 272, 272, 272, 14, 306]⟩⟩,
      [245, 224, 219, 219, 218, 218, 218, 218, 218, 218, 218, 218, 218, 218],
      ⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 18, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 47, .bit 47, .bit 84, .bit 78, .bit 105, .unit, .unit,
        .unit],
       (eval% History.signed 514 "
    AA2QAABgAA4aASyemhgRyMA4DYT0YdQHe2aX+D3+wLV1S/LboGK6qru02C9v648sxjc3suwKPzVdUztenXMo0UZZny769/
    mCpf7XVefGjGOIhUf9R3ro4kXvhs4GNUOaLvJXip1xiIh1rKKchdw8bhs4pLDNg/PfgEKL0xmit5mrn9xcAbb3YCrNMOK4
    4T8Wwhg2q/2M1fmh3Kk+8o5+gm/3g/bHMRck8ZxuBKc8Lf/2l8e7bgajxQrQgRsln2+4yjWLY0kviZhGCDYabFpJbGHmTO
    2v75AIePJnyQSZMfxTIgy7oif0ELqxOPe0iP2KvMaBhgbFtGXeXjM2BWunWCykDKki5TPJjCoANLcahxyJpUSkCCeV3vTc
    gLVXUVp/rnebCpyvM6T/N0oTu9r+6PV9IjYfK/X0jMxtdraz5jMEQg0r+QNSkhVFFjMBOtBF/eX+pIZBeiy/sOpkjeo7jP
    Roibep067oSursZU12y5RoL6hj9cLXrhO7IgMpNuUHmnirMz3Ma1ZEH8RwFl+q4iEL0X4D7KSkp5qLzdb9g2dAFM6ugWtR
    HvUockp3G9i+ttpazhWQg9t6fE5cYCl80gOMB+aW3HVz7WunNBMOCzp+Rs3M+UEHpG4pR8BClDO9gpwD8sGVLhJMC79JuM
    RGU5MI0JDfbeJM6zTMwb/q7ki7dt0iynsN4Bv/TAoi34dzRG9Qhy6P+OUwrN02uh5SgDnjrMyesgY8BTd456x+jJa5CnUU
    /6u1xwwI4LjMIjfzl96LpyvgR84UzCbxzx+2LZoiQK2urfmCPuLJmKqKTPlye7pBNUp9/6tX+aDkQ/28lHSCF89sQt6lgh
    VglsaoqkA+ghdOZOiUGqmIN1PlGvGxzfVni2ekJkHBnSOB6k63pTaA9QYqzhkB1JnPsmeQOPTxdBFxV4ONQ/VDp0RLj/nu
    iw26Njp9AnfS55ML+3guq3KU8mrnTzkF9wU1HFpCtZ7O7tVWGndvEswxcs3jEVPEoRDicFCZhJjjKNoASGkLS24eFm+EYH
    n4G7k77RD/9L01oDpjPcMnvKjt/8H98sr/BPHzr1gDgpBNEG3EdaHd1Gda6+T0qjf1Wl93XPSsGaWl355C30gBZGXJhr4e
    5qFnLGt74d0yGLdmgOoZ57zV3fyOxnfKOfwX67N+Szj1fCETOwVgyjq1ZvmO++tierSa8ovdvk23sruVfw7dIVbPAHwFpP
    VJMkVqGIyAmI/bVHkNF9dXy9N2eJnYhj+Bh6x1x6IdImjlsFEaPQKAxjvFVlaPmAGMGtZKTQ5Jd32HT9MDAGg"),
       ⟨303, 269, 11, [14, 14, 272, 272, 272, 14, 306]⟩⟩,
      ⟨270, 272,
       ⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 18, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 47, .bit 47, .bit 84, .bit 78, .bit 105, .unit, .unit,
        .unit],
       (eval% History.signed 514 "
    HQAAOAAHAAAIwiObvpMGQlbQhMKcn+oNLaTbtw8fJzQ+uiuoMN/YJMOL1xfA9QlEzPICHSB2pQLQ50UvfXqQbxvA+O4lBO
    NhJtZAzDmR7OvDIa1vWfvNTPeD6RXlSduMtSnswfX5WtBXbSwQWJi+IB8O5xDfQiKBR+L3L3j5HcpKyVYzRPU7LgVkyPh8
    WMUinbphoOG32KEV4BXHS/QPBxtAXEfW/pjJeKfFC27YyPAPONxre5pqaS+LQ+1Ds95ZZ9TdF+JAzPe4kXw9mwfJun+v+V
    RaQX+iTBD6VkJ3+82Q+N2OVAKwuZcxDGyJ2qZKEtfXNRmEDpQd1T1p6bKnqEOe8Bc8jl85LOQovl0pp8C48BUDxvNlzi92
    LOYS6LbYlqv+tQ381oZcxFA2n4ppFd2iigKcy0Fmj5M99Va4uE2NB/bLM+Z/gdk2vJyvWSbz61JKj6K/L3af6zXWHKCgts
    6pGIYLrD44qLnKT25i7qjz52fSYA6rcHLROkfc3N8EKKfSKpvucXoe0uVjoWL4R7OMIRXr4ChU3Wn/+6GLr/giljDlF+de
    iVMwOPM6ww2XaFQbvvYWiuECXFxA0+o0gF9/tX5fWB2Vz0Udf3Q5gym1Vvcg8g9a30ywiwdi8pAazDBnOBT2/LaOrokuns
    Y4m9fzKqC97j99ZayoiHH2Pj+9S8F8Ro3wH4uYZjsJK9fkyBtMU71v2BLzAvHPGZ7bpyQUaJO6LSdH4IsKiBr8INNI2xBT
    ZolWzL3DeEDsl0/zndBN7VsbcyvP5D8DiZOw/OyWO839CBubBxgI5sYX6WPIyBcLKmSSUplXdDmZ0iKEFPj2xtOoOYBGYO
    oyEbfzdZF9nScGuGTfpU8U1PxjN/dHpGVLTK/VgY/tPL+N5NxLohQmnyXrTnyBJCvBi9wTODs28iSW0ZhTP4OpInND3OHQ
    knJc3B7xUiI25wj+/9JCN2FmsjU8mYmNGaMAxKrFi73b4s4vC7tl1M9HQ+uoD+iP36N05dXtggGC9aDMD4WBNPqOVry5ZT
    2cFP2h3AWaDZ6mZBD+Xgb5hE7ofzmkBum91As0aMnDkAXev2Bdykwyeg+NGXuBd9yQjr8ed8teUD5trQ3uWWZKUsk8SlCJ
    U+pVDX8P749BJM4WkuVBx8bYJQKplPue8iNolPJMOpS5D2djsJcdwh0BmlL2b"),
       ⟨303, 269, 11, [14, 14, 272, 272, 272, 14, 306]⟩⟩⟩,
      ⟨268, 271,
       ⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 18, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 47, .bit 47, .bit 84, .bit 78, .bit 105, .unit, .unit,
        .unit],
       (eval% History.signed 514 "
    ACocAAAAAAOOAIcENMDK30M64c+cf7sxpX1Fdynv6Br+zXeXC9qrt0tX9HEchhUAx+sKNCmsrIipwgOEftdIbdmKR4USKJ
    Sruo7M2dMNlaKgT0vfIB1SB7Au5QpmeyOVl0+0YYkHcxMJlnCOoMILQKxWf1tBDUw8SdFoGKCcasCASl6tUkIXQCI5NyFk
    eLAesCapUZNIQ/b+cMaLtZix527WnqmyUIPAntsNiiBHpTjigidQxzw+3ivxFWooLsXd5dm1dVh/Wrb5PD9e2p9ugmRLWx
    H7zv/MSQl8K95g2Y1Apo5HiBAcE+BYEv2itaz/0usDeyyFrFGSSwr9EaNmPkng2tCc4f80jcZSWhS1hYO3aaZozSTkWuuC
    QF88p+IGgTxwiiYzT7/enClzrOqg5fRHKSRz/H1d/AgM/sR96FBCzRZ+JJIAgksdnTsP0I8arv+/BEsRIIVrXzK1zylqsa
    rvIaz/voY9+JXJe5n7yYD0dqREMRM/ZYaenf4UrahUxNELK3mC9/qXh38DFxBCRkA/hJCgq24CMW19+4wslFgAz+hFNlve
    7L9/IWSTO8tEEbtnH10REHxgaJD7tfQMhjI/GrPtRuNFKWcoT3xixMjkIkhJvUeEXM23cBn5tpeyqPjbBQlLyo7LKqSMOs
    KjbEuy3DYsoDv2h9fCBbV0+0o/Sutpl5w96832AOoybvCO/fSOit+qQpqhvG8es8vEhhAiLWcuY3/FqQumU0Kp7WzeO7k1
    eJMV2GGLJD8WF7+or3IDX0xAg8FbqOAH6Xo598VCHCQlA4MmBkBVJTRj/u8C2seksVUboBc+yMX0S1n1N584nfDRt7Lgb+
    m30wlBHhyBNvm0XqIxxWc/FZfYS76sLQlrHr8HpOjJdlmdqWhDyan9vgzCSjsYxGICnoAq3Aqvrg4uLafjzXJhHhfcw82Y
    HLd/0DX9TBrEU7VxhRXdVuGXU/MlOU5YXfq0YhqA6+ylzbp5ieiTIp2Hj0zjzi9zT0A+/SwnAWBoX96pAYdWhsAmnclfwf
    FKrc3CKyJp/wIGoJFNXOOwgfu2lpGrY4IIoA7Zc7Tg0o4b+aq9IFi5AzFxYucrQOMZ//2+2xDADIJ7fWW9VJkEQJI5AsVh
    Nj/iNpeLIgd7BBJsT"),
       ⟨303, 269, 11, [14, 14, 272, 272, 272, 14, 306]⟩⟩⟩⟩

def test2 : Wave.Test :=
  ⟨⟨[.bit 4, .bit 4, .bit 5, .bit 5, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 5, .bit 6, .bit 5, .bit 5, .bit 28, .bit 22,
        .bit 26, .bit 24, .bit 26, .bit 26, .bit 26, .bit 26, .bit 63,
        .bit 64, .bit 61, .bit 61, .bit 123, .bit 114, .bit 132, .unit,
        .unit, .unit, .unit, .unit],
       (eval% History.signed 582 "
    AAaAAADgABwIAWJO7vkGuzWrDmTfIZ/Ou+hmKBOGGCsNgEKqvMuWtwN/UDC5/dGuHl0K7hdNn/DNxd9fQIXejna4WLzHnj
    kZu1EGZlXpwo66CheDntPrK3d5MczqZo8qAZDG11MexYTGjqgEbDiH9nWqXzoYZKm9fMQeSaHwI6qd3WIUEAYGsSWHidSp
    wyqwAyrXYdsAwiVTS+dfsBiHWYH+X+joXXK6t4FzzadUH5OCO0Y31rEe0i816t2h/QSyC2ORHksQjlWZjvIIxLWWsdyAGH
    PEU/bxXnuX7jeznK0DspJLUZywREdgmFY+2Japf4nnHlR33i/32BxEie+qqi0THA7zFhiU5DW+U7T+oGkO9CfxWC1phbZG
    Zy195a56gKvH8tL+N+BL7wSoRE+96GyHAVLtWDlforLGLF0h+f2/HB6KRecGEDu+MRh5UUWf2D16BykU/ivgxNcQ0SS392
    1QxQC00g3s+FoOlO2CabHmroMvvxqnCnUihhk70tA1jeVVB0zwo188//6KA6x/5I5yNzl0uZ51DU7koTfK7k74FxPdHNWW
    /dkZWTHqyydC3dZZUyHtMT7ATCI+8rE+aUsZMbxtKl2LO3tKCtJ5GGtdmmUsbs0Rcl0ie9FjGK6igxHnl3P0SFpokYYC0k
    1TORHqeY3p6qhZBhPK+aGdv/jRtWsefghbRewfFkPjqc7TdDC2i9blPmWdZOS8sBPMJbLI+ox/3L6G7/WSxyVy9VhK90Nl
    xZygl1xnFRO5NmwUg5MOQtShL56FU3W/7PNv/ZAP8zTssTZ04Jv04dYShutHHQo6dLOsZGl5IyKRMGvpCG0bLSLdcDACNh
    w4i0KvG+S4JeAi69d5z6GowX0yOGH59DXmLMU/ZrLzSMb7cAGFDFdo9ldOu+H7FcWsnDuxnFLBxXQJd794WTskpjCluPJf
    CfB/0oINfoRFKQPz54fOgdmEHxmoBMZoZ8UxbWq4ZQvqOYKtRJBwTCutDCvbXLkpN9dW0wBADhhiJm4sXxRQzpV7t93AxI
    5HXCFIeU6U9f7Js/1AExeHXaSIcfFsu5oYw8fSfRNnsaZp+D2XIo2httXCJwkfS/FA6+tdZLxB8OVe8g7wJAPsEhwy6dfz
    LRFmcx+ANXbCVEeA+Kg0z/RXjzdxogo1W5z5g4XWSMExWfqr8zmLzb8qeQLVTx2JyyR0SclpSNmo1IHKA1Hz3D1G/D9QeO
    P6IAmBT8LgYCYLVBLrH0xDLFlu3QwQnVCe1jdcMlLLtyK9z44azLia5UjjIryZokhZM/bGSg8qNPiLVHcA90CyaWutHvp5
    kZkClvqqs6cP9r1tsLMGXz9hq7neAn7aug9zzIb8yLH/XQ61adXLtL7HCDgW8rfy3djShNBmJGGJrYP473QRsXGaUaCTgU
    VHkLRJmuyW9lpMMSmQCjAW6tmVh4pv9QW7SvfXWyRfMBYM0bEwrjeKXahrLdV143lZuTK+PnUxK8KWasSd11H0EMejUQ3l
    zdXT5/o87wPKC/JBU+ZmeOVz/pRRziTjvLO+MDuuEZHNghsp1r8Kg+s2ZNbkhPJpw9rSGR0mZ2yVNsyJBpacW7Lmh6xB8P
    xTilLWTDy3JlGTAN3ZhEabUi2TApdrjp8spNq6/+CXnVOKnGRvdZ9j72pXw1c3xBI+aI4tL/Z9dunFahPqD/+z6TPazVbc
    3Tlv3Rg/SE/bNKSd4e6K6rdfR78FngsJAdQmFe3CGCkKjm2MRE6ph0RW5b3n85iQaZxPWTZ9i+dtz+euaGjB8KmChjedAJ
    zy3ak5bsVJMDVv60G7IAXhElNdTHzoosBpHRQAFx/oQ3ypIb80K3Z8FlohvxA00VStAU7lgxs9SD2bphKIJN+Md6E+5pW0
    3fsh1FxLIKkflHq"),
       ⟨288, 268, 50, [53, 53, 271, 271, 271, 53, 291]⟩⟩,
      ⟨[.bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5,
        .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 21, .bit 22,
        .bit 27, .bit 26, .bit 22, .bit 25, .bit 25, .bit 26, .bit 65,
        .bit 64, .bit 60, .bit 58, .bit 111, .bit 113, .unit, .unit,
        .unit, .unit],
       (eval% History.signed 380 "
    ABUEAAAAAACCANwHLUTD6RFqPmMC3cZ87GvvDarCnNUcivBiwRIttT/Rop/TK5DCepaT+dCJplSo5frdrMlsjWaYY40EzK
    ujWUOcI2Qqh1w7Z/z8egmMMAHl/fFML1Mi8mFIZ99ws+OVWnOdxJhdL8Ywwu8F0T9A5ZSJloLzhNIxiyqYqTWzr8OH/4ky
    tRXRdrlxuBfl3KIlhpUMlTgBYtOaYDDdnGCMAKWpf7Icn692aFxPbbnRQ5XCAx/BlGTFG/nNfMa1hCAomjCf8f1SKv5T7w
    Y52utagjyv7AdslKHTzFqQvuiB2ycbvzF6X/l2R5nkPs5mT2VpC+YwaFOn4H5/XaeYR6W2kxjwaOfDyUtELDmPVgp5DXSU
    zlVURFFdTHhbTJhCyTzF57xNYtthhX8ngVTtcGXsXFxNVVfFOaf7w7vKYGcBgFa76AHBjH7SpACDkOoxoC9nbVB+yFY9Td
    pI1OJpNcMKIHEWAzh9xfnEQGZiGYvfP5TZaanLjaKb5GnQSyQh+TLauxFNynuT966tpdJ7IJh+sH50fRxQKWC0d0WKwdRL
    W//o35uV+AXUk94WKrzAQmhloo2Kgh/7YLxdKNO1gLCwnzXX0odqTTuag718NbFd/IfV+R9Crp2EreohGgh6FtQEtY96/e
    byKtZYRUBibnXOo5COcRI+uhCbHaOyMCdlorKGeJcyW6WnDwUOl7kIrqgXZtGS2BoW+L8SijOtQ/TGQ4YpIt+bTf27pzX8
    Jcq67zYQFocytkrYgN1Ln66ltA5DtjNke4u3MXXAIqvbAiCKQbGsZ16OcHPpBAwaT2j/kL/gJ/uR3gcxugiSJ7A5TsGlyT
    3uVHmyvfrQrTEb4igBWhkFQS2SXSs0qosN1ys2qPIXKp4pVdqo+ml0JBWrqcNScmM0GX3M3aOcy0AfhvaA19zzyuR1JT/p
    Pal2Xbb6TPueDCstTOwb337t99zuKr6jdMEJ1ms5N/P5G3nb6zeVx+uojywbLAir0rQo7Nd6tazVZRS29LU+qLoBFVWmEH
    pyOQ/hbOlCDn6/768Bp7lAj73E3Dt7Ms1jWae2xT3xmfxqUYTPCD1NGERVvmWgxH2jRmaffswzI9voeoAyxJeDbNTbzcZs
    S25+ityBqxpSYPYuk7Pf2T7BiOtJjWOqabg9hv7L2PhIgnSSnNYpjtIpJ1Y0LZ3FBfxlN5l3Uwh80ncUPtDEHiI6QinFk6
    60l"),
       ⟨288, 269, 11, [14, 14, 272, 272, 272, 14, 291]⟩⟩,
      ⟨[.bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5,
        .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 21, .bit 22,
        .bit 27, .bit 26, .bit 22, .bit 25, .bit 25, .bit 26, .bit 65,
        .bit 64, .bit 60, .bit 58, .bit 111, .bit 113, .unit, .unit,
        .unit, .unit],
       (eval% History.signed 380 "
    AAXQAAAAAAIMAQAOkAsheA2lqSMxcUgSX76FwghQBXuVH42bO9R/MxKqFc51ALXk6hjWC5/YaMqc5qHiNvLtXTHoOdoWY9
    vC8sPei9nuJ2kvLKIwe6BXEYNyhbVmn7BQUxpFVeQG9J2/jcRTR4n//E+5fxf5dhL5E/BGWTNtXnG/4YeY8UdNnA0BlTZS
    inxRUqB1T0W+WdbBsunHnMvu9mPJS+iFqpNktQzI+PvfQIRHshxUpsWEZxhXppC9ijG9z5A4815UdwUTvk+tVsHOdI7ORo
    B7hyXDAWRiGe7G3oEjxawNGeSV98DAL3ZpYO8qjblpUME4EMpaw7dNBJZxdoKcszzi7TE3H2PgnwvD4lbmzo/pK2pKE7RV
    nXIe6NbOzi2YBrIj3vOsdwTSK96MsAy594MebaR/NZZXNNQYFhc8YpcRUp0DSUXerj+hIU5xJ2mAfUTVrUJCqtvJbDXeiU
    SjNXcGdwaOSf9M12Rfh+Nq9dgV7SUdxEof2ZEX/3jeMVKISYVqUvtHcLaa8mzD7BAlTN3xTBlv17ajpPhAXKgDEiDFmEwp
    8GtdUrHW8MCClaf3PLQCSIQ4lstjjTIIpg/NdEvZkRW9y6VJVPe9tdX5ayFg/R7GOWhffvOikFrUBDqI5UNIOTnxJof6Sb
    4l1mtMU+oKgl1ASq1NfUqGAyz/OLt6pRl3Uy23x8I2/jeIW6cUOZwCo5jIdg4uvwN4qyGsE4yaZNBUBRNXGSnKqJTsHcqr
    iUOaNI2WaUnTHWxapPLYWsB2fVl/h0AvgaB7aEIzpc/pi1ACij44+5cpOiBWHEKCqlcmkrMH2lv1ilyrp1Vx2SIuRCHfxf
    Y5GgITs0W6l90Kj2o1fglIh4axI2/6hzDKYBXRg7VDg/nL6A3wPgO90Q0UTKipE9/ics5TR2szccUn0oF29Y7T21DvBlb0
    629R2gue3t/zGBr7tBKx0q6rzrIbtQz+wG9tiB2A2DEkLVCoFFY9UKK/cFAehYhhNKm53VlUqkLjH3p6X80pTBf1jFr2zX
    k9+ykS49PFpLyXUkmgHwtITf3KY4wnSHAdKFroWf4gBplVzGTwk8abb8iblaZaLVPwhgMJy+C+Qm2ZssEVeYBF6jNjs"),
       ⟨288, 269, 11, [14, 14, 272, 272, 272, 14, 291]⟩⟩,
      ⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 18, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 47, .bit 47, .bit 84, .bit 78, .bit 105, .unit, .unit,
        .unit],
       (eval% History.signed 514 "
    AVADgAAQAABqITZnQOsaow1iJNnrfMSphJmWXNzXiRLAkcjmn32lypF40fvrUmAT2XejeCoHQdCvNw865HB5T2nbJGUNMc
    Snc5+N6IveRVdbZJzS1uPtIUf1LuPZHGDqXzyMEtY0NMAWLkVmu2Re5XVKxDd8MtCGtZDkXadIaGTBJXiqcxx5lrXL/UJg
    xBLfL8m60p0RIuMK1kfO2zMowZYgwNlpnvWNW1je5OrBBk4Bhj9hW3ksHP6tZUu7otoNWuUFBXY96iFcqA49d0T6wsnTp5
    M1bxWKlzdoFY0oaYUgHC2TcZPBvBzJuIbVoTORdXoBuBiLpAMX4SiHTOpSs9U6uflXLFvVrdi8DJ6kGR/mg/z9H3/6m/sL
    t8+OlEt/EmG92ZPkOkH9ISQqQumpLjlWyHb+Ih/YLaDt+4i5H9XUCB3+F/pb8Nu2bUMzWqDAiTXWM4Bqa2sHZk2gcZ5Jly
    ccODCFGFA1Tidtlu97fgv9FOhnqeK4WxSHXzHNC+H64B5b2lH+gALTX1yh5sybp1VM9BSs171LlCR+h1/tL8cOabwXi9WZ
    tj+XLDSwG8/0BYQ79ZGtZIBOtJgVxH77kyzch8pr2BHVtvkx/l3K9ox5FKdGiaSzgEaWtePkLSIDvC9nwUuuXsPkwKg961
    T5uZukoA58T1HjbgnmrwSfF5A+ZnR8BmU1a4f65GpSU6gbdYkpXwanproB+sPPwY5W7WCoO4RcVsul/xrbmSO8FDtez+4S
    RZV2juhPmwnRouWb2iIJMB3KS6brypE7GAd9MV9nUAoapRkuaCgT2pfToX6CsBUIYWiwBulTSZ9+HIM5sChIS6maNP1s6Q
    HBiSjFNGgJqpjjyCC+XH9O80+6JNbvBFhqBLeodxEFY7FyJJCNiwiTTEGlmdFQ8IxC9PF4a7iAPjzVAlDf6X2QziPB/rDR
    s/Jd9RMmSejIT9Uldlv8Mt9KDV1LtI1wre8EW+maYe0/tesLyYJOw9fdPeVeGmWwQkxE684FkZlcok08jEDQ+yEV6bQ8hL
    XYhT+756F/71QBdubrOkrfDS8hyTfHbu0S7KE9t5iT7IV2K8qv3I1u9iyFAWMilPayq8G8DoxKk7epbbjRxSEikIoFzBsu
    D+wX/es7IoM1GHxVIDVYKrbWbF+HIB9cI6zC2PaIb"),
       ⟨303, 269, 11, [14, 14, 272, 272, 272, 14, 306]⟩⟩,
      [245, 224, 221, 219, 218, 218, 218, 218, 218, 218, 218, 218, 218, 218],
      ⟨[.bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5,
        .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 21, .bit 22,
        .bit 27, .bit 26, .bit 22, .bit 25, .bit 25, .bit 26, .bit 65,
        .bit 64, .bit 60, .bit 58, .bit 111, .bit 113, .unit, .unit,
        .unit, .unit],
       (eval% History.signed 380 "
    ACYCAAAAAABIAA8aOpaONOW08oTlR7iA3GhWAAQ1tJu1l4a4KtD6nQWxtwKG2hzJhTtHRNXc3t8Pi2MMDYSPyqhRzz6/3J
    Q+Bl4ry/FhPDKq+oPOoXAfRGnh0vcUwuxMVZAuyhLlQYmqjfZV2ONT3HKxH5UDNjkjpk1zKTOHYkSJkLzA5c7YEZmxksfS
    +CiqqL+siB5YF4G3lNK5msvNSPQEcXo0xAAhbUm1CIzcW/kAtwrcqNfgUEiqXca91jjShOHlxJ27NBtjIX83DAuoITAnrK
    YgwMpK2ymItB8540R/5z1yHowr8Pqu+hvxf/VwCYcrJry/TA6IEhyEEisLu9LUNGNjC0Uabc9zJjNECOPZlE2bPPSDRz29
    t5g/cxiIzqOAttEYGHnX7INQ2NfLKavQZtq09lVJ53+pDEmpg5bG0rPhOyloqWqFAgih859JxtbCfgTDBKtoj+KI3Rrka0
    ORRjz/F7I3x6g75qFFOMePRKz8v0yrmTQtrOZGazSxC87nV8T02NyzRU7bQCEYOImm7rbOhXpD85rAdkKg2AOG27BU8lE1
    xUXcYwLL+nW3MrgUlyRgBi8jazLl4VaDkSPkCmTNLuakU7hx0FmUNlo4BHKD1FCx7LgKsvDDmpG34pmbeFpRPohXRbeqaf
    H5+SfWNtit8yplFBatjMhADLEaFbPCYJCDAMSWDJ/sJtLXToKbzARHnGC7koW+OsUIR5GtaZHhOYXAyeWK1yB+90ETul63
    HkMUZg01HQGxbxCtFps5aunE2MBoHrWB5p7rLO7cohDa1hW91QSWY9bjNjx4FW82G2XAuT0qKR9G/KaEZTa679hQkt7A7C
    50nNq5h1y8XeYMy0YjNljs57AN9Zn3+PUsD4FyTXvJOvawSmllt1jnf46nam9AwwSS3oV2/dB5tYpnjddgkBczzCo+XBQv
    ZQNitDKJRyvkMKPBJ3CYf1F4Hrjj9stX8TLEDdeCbH89JgF3odoZPNDwxMrsMsh/uyBoa/xzSy6Pph9yU9VS57K2LuFWyZ
    fl4jTRCN16wnKMBMxy2eT9xuEy1FKBm9puqDJKtrSEUFc4Jajl1+JdSKxlwuZ4xgJ/6QqBEaN0O8KA4nwkM0gXN3snfJNs
    iTjYy46vG8U+E998/qsUrocxcqfLAm/ofxJhs0+5gLgHOj2+8LPyA3bzmrU"),
       ⟨288, 269, 11, [14, 14, 272, 272, 272, 14, 291]⟩⟩,
      ⟨269, 269,
       ⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 18, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 47, .bit 47, .bit 84, .bit 78, .bit 105, .unit, .unit,
        .unit],
       (eval% History.signed 514 "
    AHQOAAAAAAHPgRgMFEBJ3r2Q/NkL7KiWERgRZ1QeL4pRDG0jmDr3JnGxLzuFhr0MMM7g0rAQ2M7YYqeSF5kFEb61wd6blM
    JzXU66gs2x5dvnhieYGQ1nzC4feaQvua1LKob9LYfwGLtczZPAdfwAcvLkJgDMr57m8922XFMtGv+jDJ9F1Ck62wipft14
    K9Na10sDUg1DEhM4O1vZxLJxEKtUy1qAeo6ild8U3oZ2whBkS6ghiqPmrbPgCh5JkSNge0R58VehEHL/YWaF4rgdtjbopL
    WmNVQ52TSGrhPUSv2IkwABcWp9Cwmdo/XJSxfHqR5+3Fxhoqmq1T9oXvrS8sk+4PeWNrESLC+fre3NdIj2LQ6Mx4PRgssz
    MPj39FHeVhzeYxLQxmki1Wm3lCQ5/QN+TmaXUbF0xIbr6BMBJnzasEKkvFfZh9y6uCA0hupgtjLd+vwcpcTvOak1zuapvh
    O3RlKuL8lPECKUA2gm6Ja3jmprUikNT7upb0YplhDArzjNg27X4Uu4C/It1KNWe/3luebcbFeDJWil/T3gBNy+vxlz5/HO
    1yupJSbEeu8CQQBwS6ZuUtr5M5qLlA0xT2p/oI7Bq+rrVn6JJZg4P+I4ACXessR1urplLEpi/RcJIcjHaYGEn7lvfQcfyX
    HihSuyUrv6jfer5xMfxNcanbb5Lc+kqpDxdR8FyeSKT3PGN0x+yLPsgVUpJqWfzt0Gw9913pCj3qjnzLTpjN5mgdyxBRyL
    JB5ZpgYejx2y1NqbApGcbOHC+quW0G+iFNI4kCo5q0d5CiYwhY0FOB0+TAvByDivlg6fHwLowhzCN3fAkJEHpBLK98cDcT
    5rXDjK20jdX7AzBIqCDHMi+R/B8qE9BwF1DdOs0k9aUH7fuAHtqvxBMNbFprzVZy+kyPvgnQjHvK4Zjkcu7e5lVV91q6At
    sGQenALN3y2PnldeFxySBuD28xvgfQJR4mMJ4iy4Df327Blz/GuaDm/xZ7TPRXSOfFNTKrv+++sFwxSulQ6qXQn67vAZLK
    oMBL8wC1I6CmHbRheW+68MXXLd+jndBAyNq/sptTVaHt5+KzUAb/y0f7thfQCQwph3o54szkr4nIpONqIQYPmVsCDc3D51
    CB0aktwZBMz/tPlonQ8ur4d/Dfcz0EWXp2F51s5zPWmocB7j3cu/v1JuMuvQUnFCclrCwUm1JLYPGrsQ0FBjiHUoWQh"),
       ⟨303, 269, 11, [14, 14, 272, 272, 272, 14, 306]⟩⟩⟩,
      ⟨269, 271,
       ⟨[.bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
        .bit 18, .bit 17, .bit 17, .bit 17, .bit 17, .bit 17, .bit 47,
        .bit 47, .bit 47, .bit 76, .bit 92, .bit 105, .unit, .unit,
        .unit],
       (eval% History.signed 514 "
    FgAAOAAHAAAYfieR/2WWRhxLtN6P05xfsXYeFMIKKud1BLMhTbPYpajnCdaKvvCULcRdE3dwbi5QvDd+KRzoH9hL4vTmd8
    DYsZsURGDWNQ2bcEsJPGs4pDIHTPtk9IoEBJw0/s6UbwcYP8ahTYc+pnXZQ8pmbRPfH+jPSwH0Ir3ZbZ7fsGK6eiAwsbFB
    uDzieb6gsOHXubM3vgLz2lNJp3WF99WhnGLD/ZSLw4lTirMz1OEqCqk3UNcqRZYBjtrSNNhBD/ZBEpL9uDjyIr/rpk3t7w
    4K2/E942nWzbNaUtySrTtlHHvCEwWLTz8JPvPOtR7UTtBR+5CaDYZicLRrWsBb5CBnq7OpHU0OkJdtn/tw9ZoC2sutbN47
    +I4SEf3lRK0+DQH43TvEZyBglKsH51xixSRkg0pjGiZW4HvdZCWBl9p/e/uDIgu+6ZrFhcZQyUuihUN5QWBd3hsOzvF6SX
    l57Lc6dVAmDJU+XjMBvU/SDX8+XsfAk58GRKefLf7DICainzA5w4XywbLy3srqJtDJ6mVDTQ28gvOG3Ax+rmd42/mZTP69
    dU6ddqbCiQE/6zXF67hbLSpWNTGbI7zjQRdUeZBIOKKRm1XUtVJxQ4Bb2Ack5F3UUPXMnKv5alRAS5SKQo5Uet7NF33o1y
    1mxdS7Tk8Sqhdk2THbm9h//MU6OrRuDkIe44KfK3X7RDT1WRqpRzhrinwrEw5wTa8KdjCe8XOXLjuJMJ+198OHjyd/EUFa
    TNXodLF5WrZTOvIFsIg+I3y4kJu65B2AhFCFdCfkfHdCO6+XmdObdUHRlEaSFlmJlJostTPAdnAAOTIABskOERskazI4wp
    xbpS32x/bq7Z6P4RteEVIcEbItZZq2KpaHfhYAKqC603UoysHsnnDOr79Een9hCUAF+Zre+GQnd+nEaMlHklbf4rVEiuke
    c9NkelB+DLb0/FeVp6eYkNNnWNvPp3Zn2xs+rM+PgAMnwSlb/QItLP3WhyaiL6EK1dHyXPxl1GQ949tdE7ryPhc9/8iMO9
    8WCw2KkH4Lv3eCkxqiVg6GGBeo+d8aWrIG4PgnSrmTFXYz14bb+Eze3sk8WvgcUufqZDuHlS8hc3eAAMVBnFsvbjxNRUuU
    tHtwSNvrTf9+eE/bb4r0Ct/"),
       ⟨295, 269, 11, [14, 14, 272, 272, 272, 14, 298]⟩⟩⟩⟩

end Shannon.Axial.Certificate

namespace Shannon.Axial.Certificate.Signed01

def rows : List (ℕ × Row) := [
  (741102946975611, .slope
      ⟨[.bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 5,
        .bit 5, .bit 5, .bit 5, .bit 5, .bit 5, .bit 25, .bit 25,
        .bit 25, .bit 25, .bit 25, .bit 26, .bit 26, .bit 26, .bit 63,
        .bit 61, .bit 60, .bit 61, .bit 121, .bit 132, .unit, .unit,
        .unit, .unit],
       (eval% History.signed 357 "
    AAQQAAAAAAIAAWZYsvdWpEWALG9s1ccVH90B5GIafBamw2k6squKbNGUPTc7EwLrkDxQYUFbUF0vapaAOQSePaDa8yLw2H
    uFBVE7dY1oTPcJFprkrc1bkXj85LlIG6fpr5t9v0grtuoSeNw1y/njxD+0BmLiFkLodXg12X0MqeIaZjAQOBDeHHSetAge
    wGiCjkYIsyPGXf0eaFMeO5h8wtuloncb4YV2E+0JPsvRz4txWckBWJF+WHsOT6acw8gvHU9QMyM94Tgnh/uNfztPVzNo6c
    r1OPKXr+IbfPRKH8rCzHiN3S4p/dk1JIrGftG4Ygnf/yjVZFgQ5qlbUR6o79ySib1LVLni1jSrnaoQH+YHSi4zLGWzqG9Q
    V4Pn91gnbW9Hw/4vMVRwGETX67eA8H3U9DRdI8OwV58cp9eihN2pcRRGax5nHXc/HKt0Jqken+n8xeNP5j2vtg8iigQexf
    Y7q0KdGpLRVPPmcpBPoX5y4ralZgj6QovOeqcY1FqUSrCEhMkuJXnt93VPYvUyo0X9FFu7GHBnTswMpvm3PdKJR9rsYEO7
    tva6ibzGQgRV0vx0G6S0GG8RH0WAMRt9ok9UCRWfJ1RF73tsUXVCp7n5uFGhBLS6nvYwL3jcZ1DzZ72876DamkxAmYJRrm
    Pth+EfaJPvphB38YslSnRopJiXp6elkaGXFrDNSYXdOZ2Gl8kepayz8NACFgLQ7cZHI4MF5jnxuq76nRVblmAhEHk9f/oE
    etFEyUPXfSsDlxv/DaOhLCx3jJeLg4RLKS9R/wY79T48xieZ7xHEdHMWHEsKFg6Am20vhUkYVEnWdi0HqMV+iZAL/"),
       ⟨288, 264, 0, [3, 3, 267, 267, 267, 3, 291]⟩⟩),
  (88545128525986, .average test1 146 86),
  (51612013515290, .average test1 185 86)]

def part : Certified reference :=
  certify reference rows (eval% subtotal reference rows) (by decide +kernel)

end Shannon.Axial.Certificate.Signed01

namespace Shannon.Axial.Certificate.Signed02

def rows : List (ℕ × Row) := [
  (47752876270127, .average test2 109 86),
  (39408493119225, .average test2 121 86),
  (25543569224960, .average test2 122 86)]

def part : Certified reference :=
  certify reference rows (eval% subtotal reference rows) (by decide +kernel)

end Shannon.Axial.Certificate.Signed02

namespace Shannon.Axial.Certificate.Signed03

def rows : List (ℕ × Row) := [
  (21775481759785, .average test2 117 86),
  (20936467713122, .average test2 143 86),
  (18543607982337, .average test1 178 86)]

def part : Certified reference :=
  certify reference rows (eval% subtotal reference rows) (by decide +kernel)

end Shannon.Axial.Certificate.Signed03

namespace Shannon.Axial.Certificate.Signed04

def rows : List (ℕ × Row) := [
  (18029299534911, .average test1 191 86),
  (17623353051570, .average test2 138 86),
  (16045861487889, .average test1 147 86)]

def part : Certified reference :=
  certify reference rows (eval% subtotal reference rows) (by decide +kernel)

end Shannon.Axial.Certificate.Signed04

namespace Shannon.Axial.Certificate.Signed05

def rows : List (ℕ × Row) := [
  (10605311823058, .average test2 106 86),
  (10205675053620, .average test2 146 86),
  (7513155150163, .average test2 110 86)]

def part : Certified reference :=
  certify reference rows (eval% subtotal reference rows) (by decide +kernel)

end Shannon.Axial.Certificate.Signed05

namespace Shannon.Axial.Certificate.Signed06

def rows : List (ℕ × Row) := [
  (4913610416791, .firstSlope test2.gate),
  (3980352716929, .average test1 205 86),
  (1815097436629, .score test1)]

def part : Certified reference :=
  certify reference rows (eval% subtotal reference rows) (by decide +kernel)

end Shannon.Axial.Certificate.Signed06

namespace Shannon.Axial.Certificate.Signed07

def rows : List (ℕ × Row) := [
  (434143171742, .average test1 252 86)]

def part : Certified reference :=
  certify reference rows (eval% subtotal reference rows) (by decide +kernel)

end Shannon.Axial.Certificate.Signed07
