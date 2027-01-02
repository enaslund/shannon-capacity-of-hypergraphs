module

public import Shannon.Charts
import Mathlib.Tactic.Eval
meta import Shannon.Charts

@[expose] public section

/-!
# Transfer witnesses for the finite corrections

For each modulus the seven parameters are k, step, two slopes in
ten-thousandths, sum threshold, row cap and number of states.
Eight applications of the matrix to the all-ones vector provide a
candidate. Only the kernel-checked inequalities enter the proof.
-/

namespace Shannon.Signed
open Chart

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem bound3 : (price 3 : ℝ) / 10000000000 ≤ capacity (P 3) :=
  bound (s := ⟨1, 3, 11290, 13782, 7, 6, 6⟩)
    (w := eval% guess ⟨1, 3, 11290, 13782, 7, 6, 6⟩ 8) (by decide +kernel)

theorem bound5 : (price 5 : ℝ) / 10000000000 ≤ capacity (P 5) :=
  bound (s := ⟨2, 2, 11228, 12838, 5, 6, 6⟩)
    (w := eval% guess ⟨2, 2, 11228, 12838, 5, 6, 6⟩ 8) (by decide +kernel)

theorem bound7 : (price 7 : ℝ) / 10000000000 ≤ capacity (P 7) :=
  bound (s := ⟨3, 1, 11445, 12940, 3, 5, 4⟩)
    (w := eval% guess ⟨3, 1, 11445, 12940, 3, 5, 4⟩ 8) (by decide +kernel)

theorem bound9 : (price 9 : ℝ) / 10000000000 ≤ capacity (P 9) :=
  bound (s := ⟨4, 2, 11754, 13161, 9, 13, 10⟩)
    (w := eval% guess ⟨4, 2, 11754, 13161, 9, 13, 10⟩ 8) (by decide +kernel)

theorem bound11 : (price 11 : ℝ) / 10000000000 ≤ capacity (P 11) :=
  bound (s := ⟨5, 3, 11821, 14280, 22, 26, 20⟩)
    (w := eval% guess ⟨5, 3, 11821, 14280, 22, 26, 20⟩ 8) (by decide +kernel)

theorem bound13 : (price 13 : ℝ) / 10000000000 ≤ capacity (P 13) :=
  bound (s := ⟨6, 1, 11201, 13233, 8, 10, 8⟩)
    (w := eval% guess ⟨6, 1, 11201, 13233, 8, 10, 8⟩ 8) (by decide +kernel)

theorem bound15 : (price 15 : ℝ) / 10000000000 ≤ capacity (P 15) :=
  bound (s := ⟨7, 4, 11446, 13343, 38, 46, 35⟩)
    (w := eval% guess ⟨7, 4, 11446, 13343, 38, 46, 35⟩ 8) (by decide +kernel)

theorem bound17 : (price 17 : ℝ) / 10000000000 ≤ capacity (P 17) :=
  bound (s := ⟨8, 3, 11614, 12983, 29, 38, 28⟩)
    (w := eval% guess ⟨8, 3, 11614, 12983, 29, 38, 28⟩ 8) (by decide +kernel)

theorem bound19 : (price 19 : ℝ) / 10000000000 ≤ capacity (P 19) :=
  bound (s := ⟨9, 1, 11062, 13213, 12, 15, 12⟩)
    (w := eval% guess ⟨9, 1, 11062, 13213, 12, 15, 12⟩ 8) (by decide +kernel)

theorem bound21 : (price 21 : ℝ) / 10000000000 ≤ capacity (P 21) :=
  bound (s := ⟨10, 3, 11872, 12832, 36, 47, 34⟩)
    (w := eval% guess ⟨10, 3, 11872, 12832, 36, 47, 34⟩ 8) (by decide +kernel)

theorem bound23 : (price 23 : ℝ) / 10000000000 ≤ capacity (P 23) :=
  bound (s := ⟨11, 4, 11529, 13386, 56, 72, 53⟩)
    (w := eval% guess ⟨11, 4, 11529, 13386, 56, 72, 53⟩ 8) (by decide +kernel)

theorem bound25 : (price 25 : ℝ) / 10000000000 ≤ capacity (P 25) :=
  bound (s := ⟨12, 4, 11476, 13380, 62, 78, 59⟩)
    (w := eval% guess ⟨12, 4, 11476, 13380, 62, 78, 59⟩ 8) (by decide +kernel)

theorem bound27 : (price 27 : ℝ) / 10000000000 ≤ capacity (P 27) :=
  bound (s := ⟨13, 4, 11417, 13463, 68, 85, 65⟩)
    (w := eval% guess ⟨13, 4, 11417, 13463, 68, 85, 65⟩ 8) (by decide +kernel)

theorem bound29 : (price 29 : ℝ) / 10000000000 ≤ capacity (P 29) :=
  bound (s := ⟨14, 4, 11793, 13474, 68, 88, 65⟩)
    (w := eval% guess ⟨14, 4, 11793, 13474, 68, 88, 65⟩ 8) (by decide +kernel)

theorem bound31 : (price 31 : ℝ) / 10000000000 ≤ capacity (P 31) :=
  bound (s := ⟨15, 7, 11344, 13899, 142, 173, 136⟩)
    (w := eval% guess ⟨15, 7, 11344, 13899, 142, 173, 136⟩ 8) (by decide +kernel)

theorem bound33 : (price 33 : ℝ) / 10000000000 ≤ capacity (P 33) :=
  bound (s := ⟨16, 4, 11999, 13186, 77, 102, 74⟩)
    (w := eval% guess ⟨16, 4, 11999, 13186, 77, 102, 74⟩ 8) (by decide +kernel)

theorem bound35 : (price 35 : ℝ) / 10000000000 ≤ capacity (P 35) :=
  bound (s := ⟨17, 9, 11157, 12727, 191, 244, 183⟩)
    (w := eval% guess ⟨17, 9, 11157, 12727, 191, 244, 183⟩ 8) (by decide +kernel)

theorem bound37 : (price 37 : ℝ) / 10000000000 ≤ capacity (P 37) :=
  bound (s := ⟨18, 4, 11098, 13311, 92, 114, 89⟩)
    (w := eval% guess ⟨18, 4, 11098, 13311, 92, 114, 89⟩ 8) (by decide +kernel)

theorem bound39 : (price 39 : ℝ) / 10000000000 ≤ capacity (P 39) :=
  bound (s := ⟨19, 7, 11437, 13461, 170, 213, 164⟩)
    (w := eval% guess ⟨19, 7, 11437, 13461, 170, 213, 164⟩ 8) (by decide +kernel)

theorem bound41 : (price 41 : ℝ) / 10000000000 ≤ capacity (P 41) :=
  bound (s := ⟨20, 4, 11215, 13328, 101, 129, 98⟩)
    (w := eval% guess ⟨20, 4, 11215, 13328, 101, 129, 98⟩ 8) (by decide +kernel)

theorem bound43 : (price 43 : ℝ) / 10000000000 ≤ capacity (P 43) :=
  bound (s := ⟨21, 8, 11468, 13352, 212, 271, 205⟩)
    (w := eval% guess ⟨21, 8, 11468, 13352, 212, 271, 205⟩ 8) (by decide +kernel)

theorem bound45 : (price 45 : ℝ) / 10000000000 ≤ capacity (P 45) :=
  bound (s := ⟨22, 4, 11996, 13417, 104, 138, 101⟩)
    (w := eval% guess ⟨22, 4, 11996, 13417, 104, 138, 101⟩ 8) (by decide +kernel)

theorem bound47 : (price 47 : ℝ) / 10000000000 ≤ capacity (P 47) :=
  bound (s := ⟨23, 10, 11318, 13349, 292, 366, 283⟩)
    (w := eval% guess ⟨23, 10, 11318, 13349, 292, 366, 283⟩ 8) (by decide +kernel)

theorem bound49 : (price 49 : ℝ) / 10000000000 ≤ capacity (P 49) :=
  bound (s := ⟨24, 8, 11230, 13289, 245, 304, 238⟩)
    (w := eval% guess ⟨24, 8, 11230, 13289, 245, 304, 238⟩ 8) (by decide +kernel)

theorem bound51 : (price 51 : ℝ) / 10000000000 ≤ capacity (P 51) :=
  bound (s := ⟨25, 7, 11446, 13130, 216, 278, 210⟩)
    (w := eval% guess ⟨25, 7, 11446, 13130, 216, 278, 210⟩ 8) (by decide +kernel)

theorem bound53 : (price 53 : ℝ) / 10000000000 ≤ capacity (P 53) :=
  bound (s := ⟨26, 4, 11543, 13428, 128, 165, 125⟩)
    (w := eval% guess ⟨26, 4, 11543, 13428, 128, 165, 125⟩ 8) (by decide +kernel)

theorem bound55 : (price 55 : ℝ) / 10000000000 ≤ capacity (P 55) :=
  bound (s := ⟨27, 10, 11693, 13352, 331, 431, 322⟩)
    (w := eval% guess ⟨27, 10, 11693, 13352, 331, 431, 322⟩ 8) (by decide +kernel)

theorem bound59 : (price 59 : ℝ) / 10000000000 ≤ capacity (P 59) :=
  bound (s := ⟨29, 4, 11674, 13412, 140, 183, 137⟩)
    (w := eval% guess ⟨29, 4, 11674, 13412, 140, 183, 137⟩ 8) (by decide +kernel)

theorem bound63 : (price 63 : ℝ) / 10000000000 ≤ capacity (P 63) :=
  bound (s := ⟨31, 12, 11808, 13334, 449, 586, 438⟩)
    (w := eval% guess ⟨31, 12, 11808, 13334, 449, 586, 438⟩ 8) (by decide +kernel)

theorem bound67 : (price 67 : ℝ) / 10000000000 ≤ capacity (P 67) :=
  bound (s := ⟨33, 11, 11582, 13410, 446, 573, 436⟩)
    (w := eval% guess ⟨33, 11, 11582, 13410, 446, 573, 436⟩ 8) (by decide +kernel)

end Shannon.Signed
