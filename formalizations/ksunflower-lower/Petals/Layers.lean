module

public import Petals.Pack

/-!
# Signed layers for the finite bounds

The integers in the first three pairs are the zero masks in
`d10-4-5-2`, `u9-5-5-2c` and `u9-5-7-2c` of `masks.json`.
The last pair consists of complements of singletons.
-/

@[expose] public section
namespace Shannon.Petals
open Mask

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace Four

def pos5List : List ℕ :=
  [31, 61, 62, 79, 91, 103, 110, 115, 117, 121, 151, 155, 171, 173, 179, 188, 203, 206, 213,
   214, 220, 229, 230, 233, 242, 248, 271, 285, 295, 299, 307, 310, 313, 333, 339, 341, 342,
   346, 361, 362, 364, 372, 391, 398, 406, 409, 410, 421, 426, 428, 433, 436, 451, 457, 460,
   465, 482, 496, 535, 542, 555, 557, 565, 570, 583, 589, 598, 601, 604, 611, 618, 620, 626,
   628, 647, 653, 654, 665, 666, 678, 689, 692, 696, 707, 714, 721, 722, 737, 740, 744, 779,
   782, 787, 789, 796, 805, 806, 812, 818, 824, 837, 838, 842, 856, 865, 880, 899, 905, 914,
   916, 929, 930, 936, 964, 968, 976]

def pos5 := pack 10 pos5List

private theorem pos5_valid : valid 10 5 pos5List := by decide +kernel

@[simp] theorem pos5_card : pos5.card = 116 :=
  pack_card pos5_valid (by decide +kernel)

theorem pos5_layer : Layer 4 10 5 pos5 :=
  pack_layer (by decide) pos5_valid (by decide +kernel)

def neg5List : List ℕ :=
  [47, 55, 59, 87, 93, 94, 107, 109, 118, 124, 143, 158, 167, 181, 185, 186, 199, 205, 211,
   217, 218, 227, 234, 236, 241, 244, 279, 283, 286, 301, 302, 309, 316, 327, 331, 334, 345,
   357, 358, 369, 370, 376, 395, 397, 403, 405, 412, 419, 422, 425, 434, 440, 453, 458, 466,
   468, 481, 488, 527, 541, 558, 563, 566, 572, 587, 590, 595, 597, 602, 613, 614, 617, 625,
   632, 651, 659, 661, 662, 677, 681, 682, 684, 690, 710, 713, 716, 724, 728, 738, 752, 775,
   781, 790, 793, 794, 803, 809, 810, 817, 820, 835, 844, 850, 852, 868, 872, 902, 906, 908,
   913, 920, 932, 944, 961, 962, 992]

def neg5 := pack 10 neg5List

private theorem neg5_valid : valid 10 5 neg5List := by decide +kernel

@[simp] theorem neg5_card : neg5.card = 116 :=
  pack_card neg5_valid (by decide +kernel)

theorem neg5_layer : Layer 4 10 5 neg5 :=
  pack_layer (by decide) neg5_valid (by decide +kernel)

theorem disjoint5 : Disjoint pos5 neg5 :=
  pack_disjoint pos5_valid neg5_valid (by decide +kernel)

end Four

namespace Five

def pos5List : List ℕ :=
  [31, 55, 59, 61, 79, 91, 94, 103, 107, 110, 117, 118, 121, 124, 143, 151, 158, 171, 173,
   174, 179, 182, 185, 188, 203, 205, 213, 217, 218, 220, 227, 229, 230, 236, 241, 242, 279,
   283, 285, 301, 302, 307, 310, 314, 316, 327, 333, 334, 339, 342, 346, 355, 357, 361, 362,
   369, 372, 376, 391, 395, 398, 405, 409, 410, 412, 419, 421, 422, 425, 434, 440, 451, 454,
   457, 460, 465, 466, 468, 484, 488, 496]

def pos5 := pack 9 pos5List

private theorem pos5_valid : valid 9 5 pos5List := by decide +kernel

@[simp] theorem pos5_card : pos5.card = 81 :=
  pack_card pos5_valid (by decide +kernel)

theorem pos5_layer : Layer 5 9 5 pos5 :=
  pack_layer (by decide) pos5_valid (by decide +kernel)

def neg5List : List ℕ :=
  [47, 62, 87, 93, 109, 115, 122, 155, 157, 167, 181, 186, 199, 206, 211, 214, 233, 234, 244,
   248, 271, 286, 295, 299, 309, 313, 331, 341, 345, 348, 358, 364, 370, 397, 403, 406, 426,
   428, 433, 436, 453, 458, 472, 481, 482]

def neg5 := pack 9 neg5List

private theorem neg5_valid : valid 9 5 neg5List := by decide +kernel

@[simp] theorem neg5_card : neg5.card = 45 :=
  pack_card neg5_valid (by decide +kernel)

theorem neg5_layer : Layer 5 9 5 neg5 :=
  pack_layer (by decide) neg5_valid (by decide +kernel)

theorem disjoint5 : Disjoint pos5 neg5 :=
  pack_disjoint pos5_valid neg5_valid (by decide +kernel)

def pos7List : List ℕ :=
  [127, 223, 251, 254, 319, 367, 379, 439, 445, 446, 471, 475, 477, 487, 493, 494, 502, 505]

def pos7 := pack 9 pos7List

private theorem pos7_valid : valid 9 7 pos7List := by decide +kernel

@[simp] theorem pos7_card : pos7.card = 18 :=
  pack_card pos7_valid (by decide +kernel)

theorem pos7_layer : Layer 5 9 7 pos7 :=
  pack_layer (by decide) pos7_valid (by decide +kernel)

def neg7List : List ℕ :=
  [191, 239, 247, 253, 351, 375, 381, 382, 415, 431, 443, 463, 478, 491, 499, 501, 506, 508]

def neg7 := pack 9 neg7List

private theorem neg7_valid : valid 9 7 neg7List := by decide +kernel

@[simp] theorem neg7_card : neg7.card = 18 :=
  pack_card neg7_valid (by decide +kernel)

theorem neg7_layer : Layer 5 9 7 neg7 :=
  pack_layer (by decide) neg7_valid (by decide +kernel)

theorem disjoint7 : Disjoint pos7 neg7 :=
  pack_disjoint pos7_valid neg7_valid (by decide +kernel)

def pos8List : List ℕ :=
  [510, 509, 507, 503]

def pos8 := pack 9 pos8List

private theorem pos8_valid : valid 9 8 pos8List := by decide +kernel

@[simp] theorem pos8_card : pos8.card = 4 :=
  pack_card pos8_valid (by decide +kernel)

theorem pos8_layer : Layer 5 9 8 pos8 :=
  Layer.small (pack_size pos8_valid) (by rw [pos8_card]; decide)

def neg8List : List ℕ :=
  [495, 479, 447, 383]

def neg8 := pack 9 neg8List

private theorem neg8_valid : valid 9 8 neg8List := by decide +kernel

@[simp] theorem neg8_card : neg8.card = 4 :=
  pack_card neg8_valid (by decide +kernel)

theorem neg8_layer : Layer 5 9 8 neg8 :=
  Layer.small (pack_size neg8_valid) (by rw [neg8_card]; decide)

theorem disjoint8 : Disjoint pos8 neg8 :=
  pack_disjoint pos8_valid neg8_valid (by decide +kernel)

end Five
end Shannon.Petals
