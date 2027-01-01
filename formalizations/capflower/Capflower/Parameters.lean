module

public import Shannon.ContactPrices

@[expose] public section

/-!
# Parameters for the supporting lines

The lists give frequencies in thousandths. Multiply by a million to use
the billionth units of the shared supporting line library.
The reference values use the coordinate order of `Axial.Panel.value`.
An unused coordinate is set to zero and clipped by `Axial.ref`.
-/

namespace Shannon.Capflower
open Axial

def grid : List ℕ :=
  [20, 41, 60, 77, 91, 95, 113, 124, 150, 189, 204, 225, 253,
   291, 343, 370, 395, 405, 452, 482].map (· * 10^6)

def tritGrid : List ℕ :=
  [56, 78, 95, 129, 154, 217, 235, 295, 333, 410, 455, 529].map (· * 10^6)

/-- A reference point in billionths. -/
def reference : Book := fun i =>
  let numbers : List ℕ :=
    [0, 0, 0, 2255500550, 0, 1791515050, 35830301, 980000000,
     484265830, 218309044, 73452117, 959000000, 473613564, 299075974, 105036082, 941370249,
     466896493, 348760790, 132870094, 925201591, 462616285, 371999655, 157028292, 911168198,
     459045107, 388607646, 163930635, 907158657, 454618046, 409195974, 194991176, 889115722,
     450930081, 420388339, 213972618, 878089484, 443360566, 443360566, 256688461, 853276035,
     443360566, 443360566, 320657847, 815368530, 443360566, 443360566, 345510015, 800641427,
     420938822, 473575729, 379893820, 780221770, 364687010, 549379720, 425901377, 752683757,
     0, 0, 487750522, 715447952, 0, 0, 570226164, 665217081,
     0, 0, 615112771, 637879393, 0, 0, 653459446, 614524778,
     0, 0, 668992489, 604963791, 0, 0, 741037385, 560618305,
     0, 0, 772468602, 540998639]
  (numbers[i]?.getD 0) * 10^11

end Shannon.Capflower
