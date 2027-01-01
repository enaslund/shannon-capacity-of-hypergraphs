module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA17
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA17

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A18 -/

namespace PartA18

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁴` with 3,657 instructions. -/
def planB10 : Layout :=
  ⟨30, 0x3fffffff000010000649000000000000, false, layoutsB[10]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1145 1 (eval% numbers 1432 "
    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")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB10 orders0)
    (eval% Pages.write (rows samples planB10 orders0)) (by decide +kernel)

/-- `bin¹² × tri × shell² × bin⁹` with 1,728 instructions. -/
def planA37 : Layout :=
  ⟨24, 0x7fff0000000000000d9000000000, false, layoutsA[37]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 477 2 (eval% numbers 1168 "
    ABbfQ/9QLhJIrkVMTpc3Q97/k/+MjHrT4utqCDizZwI8r3XBy7tRD1qvxVpEW11eUd3NGfdRT3ADI6NGHI6ZK9dpDMIKk7
    Ri6puyECXaUboE9VACCZ2VulXbhIpX54zdYCIGm1ANAIQMKNuqlsxdWB1LMT1lIO9tfYCWcUB0fxdutrbzc+kwtsdN99P4
    J9FPF0IYN4tSFtMofco60K+/nkf/M5vxrTVK0vTONehSZPUMEFioP+J9+4T8tMLNp3JKx28G0lyra1oR0fHhpAZ+4Agax+
    ZFFEXB/9ctabwDyhrqHSNdXMBkLKrN2ky/rl6tm2c3JYQUxmFvR3NyOMbNn8S2CQP+en8gEMWhjQz6N/jk9mdUxmsMWjSa
    nveo4oHqIFsu3KhZabrM4MBC8QJ6CpEsnApYIGOO14nMzGOMicMdls5wcP2eughay2N15iGR0/7GBcOQk5gZ0StnlGpcow
    Ek+YOOAmqQ/Jd2yr+YTqha0cFtjiZUtUezIN/trA/w9LUpN+1DaywiejQM/fzzeGMTXMQCCEanjot59CSPl610jWVa+RXd
    F8VMB+2nDF4AY6nlJIqQK/0svaECzmOw4Pw5Ng5BjSP2FOMCs9SzIDsMC+npkZ507IxBUOvEh4sldBBo/bdSubUd37cMeZ
    UTQbO3aGpRXcPkryvrFxtjXXDKDC28lfUvLtK0sn2W2kXPsqhwaKMn2bGMefMcw3D/CsOsC/8EHdq6sjAjr2SGswJA8lDY
    D+ORgqxv32llwgeJacVUDG6AA6YmaGpgGG3HYPlg1N0XfrribjiSUTvoH9ag5IDJTEC1IG42UQt1JOWa8QTa7gd3x8h1Sx
    ulhuCwwSSnGmN32AICaXj7ZISXDWSS6qbtPSBYkqva6gRIZ3dLcHEMoPurfHxxxjKQbou+CCDqstQDfNSduJWMQhH+VXum
    Aap2giILRqHTqtLvM1zXQ5E0IqcrRsHfzZU/gpFGLykLM0jojU/nfJnFQYrRrLfHxIgHYfV5WMIGIn7z+wAlBnCnyyxV/1
    eilfBWs+K+9iKFefdSWECFvyu/hmEoHAUOjCtdL/h6fOOM35y5snrBY/0KbZRqbueyAvfgIjasLl/5Sx46XQxpJ6G5nFx4
    aiHy/M7dn9OX103bI0QL9+9rpTkv4vKPCUVfeilL7AfiwJFT0VRUQGtjZReXA4L6sAAYQdFNlcLdueYUQSH1zzCi7CULOp
    0o8C4eKQ7s20odO/XhJhoSMTdD4AkleGIk1qM9k92ve0CJ2RCmtzr6deb/FFiv1g8QgskIn0pUNCqfdpqf7/WaC0ZqtVb5
    O+/fneI50TQy/5oTGONo72GvG/mbrkGDSfbk5qxIP8qyG3zGZnn9I1sBc9Cn0F55Ak9McaWTLMNeL3dhs59qRVlvFDVF4U
    dmcKDqYKu8gCgEbmvbWUQOhJPVusmMItmHFIm8neHN4/mjL3/vYFTxSfd8dmdRSIJ4dRL2q48tgHlLGKlI58+Gv9wcOQQq
    dHKdgrAw6cOmMJLfk1GEiFH07uvyhftb5RhtSEy52xmGtl0daMNhTTaev8qfQERvB3ITmonS281CMoYgBOYopQ65j8/1T2
    kXvR/UYHCVeSfIlMAmPNdNly4DV8eLxNPFdEnwDM7W9gs0Gazm/vyomv4y7/52B9uY7uDVmc0U88MI7/btcFcL9Cc4iFq9
    +NV5F6nzFgbQNTB9/Y6xPz+5kwf9Zg+Gk1chHjTai+6R/ug0awpaWRmVDHafhupHCKWEwXdoKk/j5lFkxYxIm6Eu07lH93
    vQhGhOLuYt37vhoEkAMha")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planA37 orders1)
    (eval% Pages.write (rows samples planA37 orders1)) (by decide +kernel)

def orders2 : List Row :=
  readRows 477 1 (eval% numbers 778 "
    JyHZctyxS3Mg6qCAxGJyzFLldtkhjHWEJGHFHZQ2OW55bYdthh5LLDsBsVfKlJS0lUPLp96Wk9ZcoBauJNFjE7u05oMT6N
    8pW+OyZ5WqFPQKAF20OMgrmgWi8TcfwKaexEPV+QqBhWstUPFEQIhScZMPdhK2idTlb9xw+kq9AYOMBN1Gu0UwNI2kKJQ0
    T12fJ/U7G5S0EHb5wGVieucNM6AnpvqEHfVAMd9X17TrQC29PSE2PAFK82vfDpWNDYeeyyOEnZblkZa4+1r9Sr79pMDA7Y
    H5Vsbs9dJOw7DN4Tny0CtZzuVseLMM8DgoBi/pVBEuCOjyAEQUGprPjD1Pfsgukq5GgKz7dbJuIcVe4y4vNIjCCE/rPDcK
    8CfmTkFw1wIkhvEALMSJrzE7Zi/2IMdPZvkQOWj7pjJukowqXtva3p6tAo5C9QG+fQgcZyN0x4fOvv+Sg3QI4PCwwIshsp
    Y4fjFoF8hhBToBu/GSPfyoO7xnGjINw49XKS4LQVPB9fonDiEAU37FblyDW/pDNAtBdA3lfQxjjBdxHeUJPTvAC2knpRCC
    JAcLS0x8Kna7X/Uwe6iq7SlYmKDfIZb4d3JK/+Ow+SDpRPp2K7y02ra0VEXukKZMV9kvaDOlL0ArwqFO06K9mGpuQ9V/rr
    ogsmBpeguynv2JJUNTb8s1M+z44EA8F4pIasVzGoXUfHr6LrmI5ehlHelF39lcPs1C+Bi0sifPDHTxtupWaBfKHa18KJes
    HkI1PHHkVJRNnvZsHoByD8cxtH2kwHrp7B6MVcpvQ/VHo8e6oAcxM0K2+NFWJH+2o+f6IDryuSuXoUvSg/I/nZz+mTnFfN
    Q9S1SCWuU/s+lQZ4h3SCEKtHZovehggjkEkEPRQzj+TpgNOYQiJegDy8ya2Rwsit9jOG+O5BA1ktDBWrkkR1KsM1BggJ7g
    JcZ8YaeZMjq38ipNPRLKZ9XXM2S8FlcETbiszlO5oEYBDFJLOB4OQn42oRPIeBGdq4GozfvEUFV6/aMyTfGfw6dGgSNmpx
    LIGNyo4z2suWUFr")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA37 orders2)
    (eval% Pages.write (rows samples planA37 orders2)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA17.total.add sum0).add (sum1.add sum2))

end PartA18
end Shannon.Flower.Wide.Certificate
