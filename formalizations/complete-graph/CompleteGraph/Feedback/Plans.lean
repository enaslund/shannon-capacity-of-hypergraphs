module

public import CompleteGraph.Lines.Plans
public import CompleteGraph.Feedback.Checker
public import CompleteGraph.Feedback.Split

@[expose] public section

namespace Shannon.Complete.Profiles
open Flower.Wide Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

def plant330 : Plan := ⟨⟨[], [3, 2, 1, 0, 0, 0, 0, 0, 0]⟩, (.ord (.ord (.ord (.signed (.row [263, 135, 71, 39, 23, 15]) (.ord (.row [511]) (.row [455, 423, 343, 183, 119, 207, 303, 111, 287, 159])) (.row [63, 95, 175, 335, 399, 311, 215, 407, 231, 359])) (.add (.ord (.signed (.row [390, 326, 294, 278, 270]) (.row [318, 414, 462, 486, 374]) (.row [350, 430, 470, 366, 438])) (.ord (.ord (.ord (.row [246, 238]) (.row [222])) (.add (.row [198]) (.ord (.row [190]) (.row [166, 150, 142])))) (.ord (.row [102, 54, 30, 78]) (.row [86, 46])))) (.row [7]))) (.add (.ord (.ord (.signed (.row [389, 325, 293, 277, 269]) (.row [317, 413, 461, 485, 373]) (.row [349, 429, 469, 365, 437])) (.ord (.ord (.ord (.row [245, 237]) (.row [221])) (.add (.row [197]) (.ord (.row [189]) (.row [165, 149, 141])))) (.ord (.row [101, 53, 29, 77]) (.row [85, 45])))) (.signed (.row [260, 132, 68, 36, 20, 12]) (.ord (.row [508]) (.row [452, 420, 340, 180, 116, 204, 300, 108, 284, 156])) (.row [60, 92, 172, 332, 396, 308, 212, 404, 228, 356]))) (.row [6]))) (.add (.ord (.ord (.ord (.signed (.row [387, 323, 291, 275, 267]) (.row [315, 411, 459, 483, 371]) (.row [347, 427, 467, 363, 435])) (.ord (.ord (.ord (.row [243, 235]) (.row [219])) (.add (.row [195]) (.ord (.row [187]) (.row [163, 147, 139])))) (.ord (.row [99, 51, 27, 75]) (.row [83, 43])))) (.signed (.row [257, 129, 65, 33, 17, 9]) (.ord (.row [505]) (.row [449, 417, 337, 177, 113, 201, 297, 105, 281, 153])) (.row [57, 89, 169, 329, 393, 305, 209, 401, 225, 353]))) (.add (.ord (.signed (.row [258, 130, 66, 34, 18, 10]) (.ord (.row [506]) (.row [450, 418, 338, 178, 114, 202, 298, 106, 282, 154])) (.row [58, 90, 170, 330, 394, 306, 210, 402, 226, 354])) (.ord (.signed (.row [384, 320, 288, 272, 264]) (.row [312, 408, 456, 480, 368]) (.row [344, 424, 464, 360, 432])) (.ord (.ord (.ord (.row [240, 232]) (.row [216])) (.add (.row [192]) (.ord (.row [184]) (.row [160, 144, 136])))) (.ord (.row [96, 48, 24, 72]) (.row [80, 40]))))) (.row [1]))) (.row [4])))⟩
theorem plant330_ok : plant330.check = true := by
  apply Split.checked <;> decide +kernel

def plantx7 : Plan := ⟨⟨[1, 0], [2]⟩, (.signed (.row [0]) (.signed (.add (.row [1]) (.row [3])) (.ord (.row [14]) (.add (.add (.row [11]) (.row [15])) (.row [7]))) (.row [5])) (.ord (.row [17]) (.ord (.add (.row [10]) (.row [12])) (.add (.row [9]) (.ord (.row [4]) (.add (.row [2]) (.row [6])))))))⟩
theorem plantx7_ok : plantx7.check = true := by decide +kernel

def plantx5 : Plan := ⟨⟨[1, 0], [2]⟩, (.signed (.row [0]) (.signed (.add (.row [1]) (.row [6])) (.ord (.row [17]) (.add (.add (.row [11]) (.row [12])) (.row [4]))) (.row [8])) (.ord (.row [14]) (.ord (.add (.row [10]) (.row [15])) (.add (.row [9]) (.ord (.row [7]) (.add (.row [2]) (.row [3])))))))⟩
theorem plantx5_ok : plantx5.check = true := by decide +kernel

end Shannon.Complete.Profiles
