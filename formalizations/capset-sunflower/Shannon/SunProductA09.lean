module

public import Shannon.SunLayoutsA
public import Shannon.SunLayoutsB
public import Shannon.SunProductA08
import Mathlib.Tactic.Eval
meta import Shannon.SunLayoutsA
meta import Shannon.SunLayoutsB
meta import Shannon.SunProductA08

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Product comparisons, part A09 -/

namespace PartA09

/-- `bin¹⁶ × tri³ × shell × bin⁵ × corner × bin⁴` with 3,657 instructions. -/
def planB28 : Layout :=
  ⟨30, 0x3fffffff000010000649000000000000, false, layoutsB[28]!, by decide +kernel⟩

def orders0 : List Row :=
  readRows 1145 1 (eval% numbers 1417 "
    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")

def sum0 : Subtotal samples :=
  subtotal (rows_ok samples planB28 orders0)
    (eval% Pages.write (rows samples planB28 orders0)) (by decide +kernel)

/-- `bin¹³ × tri × shell² × bin⁴` with 1,264 instructions. -/
def planB21 : Layout :=
  ⟨20, 0xfffff0000000000006c8000000000, false, layoutsB[21]!, by decide +kernel⟩

def orders1 : List Row :=
  readRows 432 3 (eval% numbers 1613 "
    AC5L4Lnm3SzL07SQRnJdr6BPQK2Od7CAGItFjgVTaSxsCyCwf0vT5ROhrNLsAcI1E+Oneb4pJngPzSgoMKUedgASbQiGOY
    +CTHRr8GkRd40Wu/oHBBbn06kCjRyXyCodzetPCWLBJ8w/WwE+G9IkG8KYS3bD/B9FNx43Shucp9SxF1vtfW6Ttk4fA/nH
    D5tznC5omVhMZDsOYx8owy/8IIOMkEqb7suUNkbiH9DRRjfwL/Zmd0lyscCspmcJOOrY7sHIChFv4L8spGOuR3qMxeltVH
    sSwrSd4NoJGG2Nrpr5q9gbb3VdnPx2AwSipzLrldPf5grU/xgXHqq4rP9HmrUTTXY9DD/0rPSd9BrXl5cEw/c3pqYCuw1x
    A8XKYPgKksJ3SduV5hKU9a+XetAcQNUq++qmvYSNr0kZoZ4wjF6XfpnxKxD8bmyHa9aoKs1dnGje6iCtYG4618t3ELrbN2
    Q8blq7MOaqYUMWi5BxvNP7HZ4s4hLEynpv1VyPj088Sq+6MHak7/87YJP+nm+4B2k4F/cZPRlYH1aPzp/amFwr0lDrTqei
    UKPPIJAtVbk8UtE8eGwd4MZwWXujPCrwU8nkJHPDPgtl8FHhZ1fKwdy9D7aVUXlvqlu1xuCL3hE3V7G7qidAJEte0z5fiS
    GbwHv46li0qMadQcFtNvO9b8mHqfINvwyXjl7X/Z4hCPYY1sC/3ladc12r7d3lcwMjvYPSczCg0uQxY04bWtBW841JJmTe
    Cf+tGrgOx00H49XPkBtYF/QF/1ha1gfv2dJ+rtJB9Zxyo8qhvTP/UqGUwsioWW6ALab7JaWzsTIZ/qdqa+wW5oRo0v2WVA
    Jz3/jnG3rW8s1ICMAYL7UD2kOPomoq/COChoS2aTSJMPKBxBZXBem5M86ukNiF32swJm6+1SaYuAk+bVuVa0row+lR8JR2
    LwtYj9bA4VIVbH/8z1r1vYGTv3eIjmJD+xpC8fepQdO11TuhdDPMgvs/wz8Bhe88nHlrVUqyR+mxs40HLFiF4Ln3EPwmuE
    UtfTFEz836dMdMSFZrJxa4qtvd6CEwr2xbQEiR05ILQm7S/P7udd97Ikamu2caBz+11EWtlzr2X3K2oB6E1LTRnnJNy5hp
    pkdG5OitWd+9fYBxds2AjaQB3WZ8mz06R2y1XmkIlU2fNif3zW2t1839ZAyqb3nYbn065V2O/ch+FP7SInQhSfsCLD3DKE
    NU4AzpIubNwmP/V2+cR/5wwDpMe5dNuaWf0GiX6DwVTTfPf2xugi6g9CkWPtQ2aHnGasA0hEB4diaDHImalx++CL9iVDfE
    soP7vqJQZkgeEDQv9RxDsrbvCvUNtyJlC4ORxwQx06J+ctBqUA4fDsWyPVRLqLlUKZzs/KIUTE/uh9Pvj/WqGlBP5Fpwqv
    8UhCXGsTWuDZ+WPOdiLq0aNPSGEqjZIDHVlcKqnTdwbfVEw1Nd1zORh50zKsuKUE51Oja9+uGQIt0idvO2a47RO2P2AvWN
    go8nNUMxiTeTCMsjs8I1ASJIoX2QnG1VHOoJMmOotORBnup0defIMk9LdXAGsGF/PEePf9+rbI2KxbYdeFu+mD54ugRWcL
    eb59zSFWqEj8PrHO1PJbkO1GyDI1SLW5h/gJ7Mt2ehsHoidn1pbL1ZgNhXnFNDCmL6wPuPlBY6PPn7xHdc6co0liFSdTw5
    OG2eNbnOd9KBCH4jwDSF/ueqBynlQYJ9PVaCeL+tdDksoamrTXnIfuUvdAxqftHFY3MTLv1YY3dr466ACC4BXg+hhLN2yR
    GtuK4QnjbDcOj45sdN1J6xUWBzn8dpIELXLTBNOZ1UombFb2iC9s7CaWLph/8n1WZT58icmH+2mT63MaZtLnM1u3WwICyI
    F74Oj6OtaRv/on5dMGtrT9o0u4k5o/ybBPhH4zX0aewAuIWQcbL2Jt98XWxDtkVMfBypq6KceyoWiaw5iAZONKU08rj7hi
    Ux/slAmwt8S+AErbg6ET1dlgMDJPKBaDiw+59Pp99ieap5xr5KkWO3rTmBfRDMKwZiJ2kbgCpa2TSgmTJOIfLolIKEMEl5
    M5lryys9rP+aZWQcdVw/NsQQ7Ov6ypTJ4UlpQM90aQGMsEdWEuMUCfnAlmtO2BTCf6DJIr31ueKy5xQ3RDzCitxWZuGIXh
    kdCi6PZaQY2/Aaih0YjRabgBtQ3Db7deDx+M6+4IH+uWR0VS2w3T6QBUGpLq3K2HoIoAaagRnIvyXSaN41G1JUE6eFiCrW
    k6BE+86dtbIeGbPKx3LTocNBoY1r2e3w+GRHLGRF4jTFpz1Aq9AK4PlZDu03Nd0QYrh6d1KYeqZkksWSMLeqz9+ui4kuU2
    I2oC8NXh+ITts9gbe0kblbJq7kluWJ55YQ71m99uvKAQoqzbjr7gEDAoqSoBuZ+7MkboKY9wYFEnz2bgsNAX2Z5jJk/dho
    W+dv4/TSWwdMt+lAyCViIItPGaMV9ls8D3L1hTFJD9YNJwujo1waCDKJLFD17JkKUV5e5JE7nWSFBPLeuvdTzJiYBoG0FM
    P9Ohme4dzRIbg5EtkQoezGqIMRpTXtl7EupZYp2TTnBHbqGQixza+EqTf42MS/dKq7SFWUPEQ1Ge1IX5z")

def sum1 : Subtotal samples :=
  subtotal (rows_ok samples planB21 orders1)
    (eval% Pages.write (rows samples planB21 orders1)) (by decide +kernel)

/-- `tri × bin⁸` with 455 instructions. -/
def planA55 : Layout :=
  ⟨9, 0x1ff000000000000000000000001, true, layoutsA[55]!, by decide +kernel⟩

def orders2 : List Row :=
  readRows 103 5 (eval% numbers 379 "
    AFlLgCAUNRtsMKm6fE4Gs1lDnRLG6QYdKKARdDswOuAXep8sxALDmNr8iDlvhkIODT0Q25zlXNz9q/yW+ocJjBNlduX2jf
    UcYEOxSNTLp5ExwYAAQquN+OkR4GqXPQXvz0ZDTQzwJWLoQEmLMStVYSdL54+gNxVAJ7JD6Uk/cyr9Kaov66hbttovS8N3
    +ptKEUAu901Vb+iAMmUg5zBc/bH4hbMcCPCbeG5vCUnZQDaBamJHXoZSjohKNYa1J93MlijMb3aVd9UqVordAhgfn0WhRA
    GrZq3ttKUiXi/9bl2fRTxVoqgvwiJxsfC7z+a5rZo/MCOyd+YJGFc/n8R02IvYqE+uEg+4KvxKZPSbzXVxtytTLMDpkbTC
    hAgvq4FDRFB7EvVJjZRSPffJy3Fcf5vvs6GL/DWEKoRrzZ7jrXoydHfok/pQfd79Ia6MzsnQHFa5whqYNw+uARR11b/hWa
    JiEH0b1II/CDr+FcfDyqLMIj00xRH2h9N7Y3RU6q6nMBQ1pVKOHT+hIvNLDQKA9SP26SxE8bIUnEnRosxxlXmUnqRXGsT4
    9prkG96bWjSYcRc")

def sum2 : Subtotal samples :=
  subtotal (rows_ok samples planA55 orders2)
    (eval% Pages.write (rows samples planA55 orders2)) (by decide +kernel)

/-- `tri × bin²` with 16 instructions. -/
def planA13 : Layout :=
  ⟨3, 0x7000000000000000000000001, false, layoutsA[13]!, by decide +kernel⟩

def orders3 : List Row :=
  readRows 4 1 (eval% numbers 24 "
    AAYcChMijmosdWXZ5jIkYc9/lYalKiTGozbV2PD")

def sum3 : Subtotal samples :=
  subtotal (rows_ok samples planA13 orders3)
    (eval% Pages.write (rows samples planA13 orders3)) (by decide +kernel)

def total : Subtotal samples :=
  ((PartA08.total.add sum0).add (sum1.add (sum2.add sum3)))

end PartA09
end Shannon.Flower.Wide.Certificate
