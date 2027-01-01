module

public import Capflower.Dual

@[expose] public section

/-!
# The rational lower bound

Each pair gives a positive integer multiplier and its inequality.
The small indices refer to the grids in `Parameters`, starting at zero.
A parity program counts back from the most recent result, with zero
for the last one. Its binary line codes have the offset given in `Lines`.
-/

namespace Shannon.Capflower.Certificate
open Tensor Target Tangent Axial

def rows : List (ℕ × Row) :=
  [
   (171995, .loY 0), (13076118, .loY 1), (70918648, .slope 1), (3029153, .contact 0 1),
   (27915369, .contact 2 1), (47755603, .contact 2 3), (135917784, .contact 3 4),
   (198891363, .contact 4 3), (1031529984, .contact 4 5), (1370425998, .contact 5 4),
   (72329560, .contact 5 6), (212184444, .contact 6 5), (28474202, .contact 6 7),
   (142476338, .contact 7 6), (26717086, .contact 8 7), (7104151, .contact 8 9),
   (152412976, .contact 10 9), (26573964, .contact 11 10), (21937884, .contact 11 12),
   (10857859, .contact 12 13), (499490, .contact 13 14), (38915305, .contact 14 15),
   (3075354, .contact 15 14), (41068154, .contact 16 15), (190373722, .contact 16 17),
   (40831556, .contact 18 17), (7525884, .uniform 6), (244374047, .uniform 7),
   (50912551, .uniform 9), (20812418, .uniform 10), (9456868, .trit 2 3), (3692252, .trit 3 4),
   (27506606, .trit 5 4), (121894860, .trit 5 6), (5466451, .trit 7 8), (8818999, .trit 8 7),
   (4352233, .trit 8 9), (7704781, .trit 9 8), (126956, .trit 11 10),
   (12640094, .quad 0 2 2 11 16 15 6), (51372635, .quad 1 2 2 10 16 15 6),
   (530341, .quad 1 2 2 11 16 15 6), (47560003, .quad 2 2 2 9 16 16 7), (22991608, .cube 18),
   (977008392, .cube 19),
   (194382502, .parity
      [.trit 3, .unit, .bit 3, .bit 3, .bit 3, .bit 3, .bit 8, .bit 13,
       .bit 15, .bit 18, .bit 19, .bit 19]
      [.pair 2 6, .step 0 3 1 0 3 20, .pair 1 8,
       .step 0 0 16 0 0 0, .pair 6 8, .step 0 1 8 0 1 0,
       .step 2 6 10 0 0 1, .step 6 8 2 6 8 0, .step 2 2 3 0 1 0,
       .step 2 2 5 0 0 1, .step 2 3 2 8 8 0, .step 2 3 4 0 1 0,
       .step 2 3 5 0 0 1, .step 2 4 2 2 4 11, .step 2 4 4 0 1 0,
       .step 2 4 5 0 0 1, .step 2 5 3 2 5 10, .step 2 5 4 0 1 0,
       .step 2 5 5 0 0 1, .pair 7 8, .step 0 1 11 0 1 0,
       .triangle 1 6 5 8 7 6 0, .step 1 6 9 0 1 0, .step 1 2 3 1 2 9,
       .step 1 2 4 0 1 0, .step 1 3 3 1 3 9, .step 1 3 4 0 1 0,
       .step 1 4 3 1 4 9, .step 1 4 4 0 1 1, .step 1 5 3 1 5 9,
       .step 1 5 4 0 1 1, .step 12 7 15 0 0 1, .pair 6 10,
       .pair 8 10, .step 0 1 14 0 1 1, .step 1 2 3 1 2 8,
       .step 1 2 4 0 1 1, .triangle 4 8 7 10 8 6 0, .step 3 6 9 0 1 1,
       .triangle 5 7 10 10 8 7 1, .step 5 7 14 0 1 1, .step 1 2 3 1 2 8,
       .step 5 7 14 0 1 2, .step 3 6 8 3 6 13, .step 5 7 14 0 1 2,
       .step 1 2 4 3 6 13, .step 1 2 5 0 1 2, .step 1 3 4 1 3 7,
       .step 1 3 5 0 1 2, .step 0 4 5 0 4 6, .step 0 5 5 0 5 6,
       .step 19 10 20 0 0 2, .pair 9 10, .step 0 1 15 0 1 1,
       .triangle 1 7 11 7 9 10 11, .step 1 7 14 0 1 2, .pair 10 11,
       .step 0 1 16 0 1 2, .step 1 6 8 1 6 12, .step 1 6 9 0 1 2,
       .triangle 3 7 11 7 10 11 11, .step 0 6 9 0 6 12, .step 2 7 14 0 1 2,
       .triangle 6 8 13 8 10 11 11, .step 6 8 15 0 1 2, .step 1 6 9 1 6 12,
       .step 6 8 15 0 1 3, .step 3 7 13 3 7 17, .step 27 11 18 0 1 4,
       .step 26 11 19 0 2 5, .step 0 3 5 0 3 5, .step 0 4 5 0 4 5,
       .step 0 5 5 0 5 5, .step 0 6 10 0 6 10, .step 22 11 20 0 0 2,
       .triangle 18 9 14 9 10 11 10, .step 0 7 13 0 7 17, .step 21 11 19 0 1 4,
       .step 15 9 18 0 6 10, .step 0 2 5 0 2 5, .step 4 8 14 16 9 21,
       .step 16 9 18 0 1 4, .step 15 9 19 0 6 10, .step 0 7 15 4 8 17,
       .step 0 2 5 4 8 17, .step 0 3 5 0 3 5, .step 0 4 5 0 4 5,
       .step 0 5 5 0 5 5, .step 13 9 20 0 0 2]),
   (101322784, .parity
      [.trit 7, .trit 4, .bit 4, .bit 9, .bit 9, .bit 9, .bit 9, .bit 17,
       .bit 18, .bit 19, .bit 19]
      [.pair 3 4, .step 0 0 5 0 0 0, .step 0 1 15 0 1 0,
       .step 2 5 3 2 5 21, .step 2 5 8 0 0 0, .step 2 5 11 0 1 1,
       .step 2 6 4 2 6 20, .step 2 6 9 0 0 0, .step 2 6 11 0 1 1,
       .pair 0 7, .step 0 1 17 0 1 1, .pair 3 7,
       .step 0 0 9 0 0 0, .step 2 3 10 0 1 1, .triangle 2 2 2 7 3 2 0,
       .step 2 2 5 0 0 0, .step 2 2 6 0 1 1, .triangle 5 4 4 7 4 3 0,
       .step 0 2 3 0 2 10, .step 3 4 10 0 0 0, .step 3 4 11 0 1 2,
       .step 2 5 7 2 5 16, .step 2 5 10 0 0 1, .step 2 5 11 0 1 2,
       .pair 3 9, .step 0 0 10 0 0 0, .step 25 9 5 25 9 0,
       .step 1 4 10 0 0 0, .step 1 5 7 24 9 21, .step 1 5 10 0 0 1,
       .step 0 6 10 0 6 12, .step 22 9 19 0 1 2, .pair 7 9,
       .step 0 0 15 0 0 1, .triangle 1 3 8 9 7 3 0, .step 1 3 10 0 0 1,
       .step 1 4 9 1 4 14, .step 1 4 10 0 0 2, .step 1 5 9 1 5 14,
       .step 1 5 10 0 0 2, .step 0 2 6 0 2 7, .step 17 9 20 0 1 2,
       .pair 9 10, .step 0 0 15 0 0 2, .step 1 3 9 1 3 14,
       .step 1 3 10 0 0 2, .step 1 4 9 1 4 14, .step 1 4 10 0 0 2,
       .step 1 5 10 1 5 14, .step 1 5 10 0 0 3, .step 0 6 10 0 6 12,
       .step 19 10 20 0 1 2, .triangle 9 7 14 7 9 10 10, .step 0 3 10 0 3 14,
       .step 8 7 17 0 0 3, .step 0 2 6 0 2 7, .step 8 7 17 1 4 12,
       .step 1 4 11 1 4 12, .step 1 5 11 1 5 12, .step 1 5 11 1 5 12,
       .step 18 10 20 0 1 3, .step 2 6 11 2 6 12, .step 10 7 19 0 1 3,
       .step 3 6 11 3 6 12, .step 3 6 12 0 1 3, .triangle 22 8 14 8 9 10 10,
       .step 0 3 10 0 3 14, .step 21 8 17 0 0 3, .step 20 8 18 0 4 12,
       .step 0 5 11 0 5 12, .step 0 6 11 0 6 12, .step 16 8 19 3 7 20,
       .step 0 4 11 3 7 19, .step 0 5 11 3 7 19, .step 0 6 11 3 7 19,
       .step 12 8 20 0 1 3, .step 11 8 20 0 2 6]),
   (193963814, .parity
      [.trit 7, .trit 6, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 4,
       .bit 4, .bit 4, .bit 4, .bit 4, .bit 4, .bit 12, .bit 17, .bit 17,
       .bit 19, .bit 19]
      [.pair 1 16, .triangle 0 0 18 16 1 0 11, .pair 14 16,
       .step 0 0 15 0 0 1, .step 2 14 16 0 1 4, .step 2 2 4 2 2 9,
       .step 2 2 5 0 0 1, .step 2 2 6 0 1 4, .step 2 3 4 2 3 9,
       .step 2 3 5 0 0 1, .step 2 3 6 0 1 4, .step 2 4 4 2 4 8,
       .step 2 4 6 0 0 1, .step 2 4 6 0 1 4, .triangle 11 13 10 16 14 13 0,
       .step 11 13 12 0 0 2, .step 1 2 5 1 2 8, .step 1 2 6 0 0 2,
       .step 1 3 5 1 3 8, .step 1 3 6 0 0 2, .step 1 4 5 1 4 8,
       .step 1 4 6 0 0 2, .step 8 13 14 0 1 4, .triangle 20 17 14 14 16 17 10,
       .step 0 13 11 0 13 15, .step 9 17 18 0 0 3, .step 0 2 6 0 2 7,
       .step 0 3 6 0 3 7, .step 0 4 6 0 4 7, .step 6 17 20 0 1 5,
       .step 1 5 6 1 5 6, .step 1 5 6 0 1 5, .step 1 6 6 1 6 6,
       .step 1 6 6 0 1 5, .step 1 7 6 1 7 6, .step 1 7 6 0 1 5,
       .step 1 8 6 1 8 6, .step 1 8 6 0 1 5, .step 1 9 6 1 9 6,
       .step 1 9 6 0 1 5, .step 1 10 6 1 10 6, .step 1 10 6 0 1 5,
       .step 7 15 18 7 15 19, .step 7 15 19 0 1 5, .step 6 15 19 0 8 6,
       .step 5 15 19 0 9 6, .step 4 15 19 0 10 6, .step 0 11 6 0 11 6,
       .step 0 12 6 0 12 6])]

theorem normalized (V : Global cf) : 1 < d (V.val cap) * V.val cf :=
  exclude reference rows (by decide +kernel) V

end Shannon.Capflower.Certificate
