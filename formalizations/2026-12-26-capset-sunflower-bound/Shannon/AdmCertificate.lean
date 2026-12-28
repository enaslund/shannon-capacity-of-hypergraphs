module

public import Shannon.AdmChecksH

@[expose] public section

/-!
# A strict lower bound on the admissible capacity

There are 1,059 comparisons. The inputs consist of signed, directional
and four-letter contacts. The constructions include products on parity
classes, ordered pivots, marked letters and finite evolutions. An
integrated binary step can also be used inside a larger product.

The transfers preserve all earlier estimates. Summing the invoices
cancels the multiplicities on the shared estimates exactly. The final
integer comparison includes the full cost of rounding and the largest
possible contribution of the remaining logarithmic terms.
-/

namespace Shannon.Adm.Partition
open Certificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem record : 1.929389206059749833994664655182 < capacity (Ak 2) :=
  Transfer.lower
    (Transfer.append (Transfer.append (Transfer.append (Transfer.append (Transfer.append paid0
              paid1)
            (Transfer.append paid2
              paid3))
          (Transfer.append (Transfer.append paid4
              paid5)
            (Transfer.append paid6
              (Transfer.append paid7
                paid8))))
        (Transfer.append (Transfer.append (Transfer.append paid9
              paid10)
            (Transfer.append paid11
              (Transfer.append paid12
                paid13)))
          (Transfer.append (Transfer.append paid14
              paid15)
            (Transfer.append paid16
              (Transfer.append paid17
                paid18)))))
      (Transfer.append (Transfer.append (Transfer.append (Transfer.append paid19
              paid20)
            (Transfer.append paid21
              (Transfer.append paid22
                paid23)))
          (Transfer.append (Transfer.append paid24
              paid25)
            (Transfer.append paid26
              (Transfer.append paid27
                paid28))))
        (Transfer.append (Transfer.append (Transfer.append paid29
              paid30)
            (Transfer.append paid31
              (Transfer.append paid32
                paid33)))
          (Transfer.append (Transfer.append paid34
              paid35)
            (Transfer.append paid36
              (Transfer.append paid37
                paid38))))))
    (by decide +kernel)

end Shannon.Adm.Partition
