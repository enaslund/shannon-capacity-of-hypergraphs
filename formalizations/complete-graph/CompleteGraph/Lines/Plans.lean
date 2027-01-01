module

public import CompleteGraph.ProfileProduct

@[expose] public section

namespace Shannon.Complete.Profiles
open Flower.Wide Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

def planselfS : Plan := ⟨⟨[], [0]⟩, (.ord (.row [1]) (.row [0]))⟩
theorem planselfS_ok : planselfS.check = true := by decide +kernel

def planselfA : Plan := ⟨⟨[0], []⟩, (.signed (.row [0]) (.row [1]) (.row [2]))⟩
theorem planselfA_ok : planselfA.check = true := by decide +kernel

def planbinary : Plan := ⟨⟨[], [1, 0]⟩, (.signed (.row [0]) (.add (.row [1]) (.row [2])) (.row [3]))⟩
theorem planbinary_ok : planbinary.check = true := by decide +kernel

def planpentx : Plan := ⟨⟨[], [0, 0, 0, 0, 0]⟩, (.signed (.ord (.row [3, 6, 12, 17, 24]) (.row [0])) (.row [11, 13, 21, 22, 26]) (.row [31]))⟩
theorem planpentx_ok : planpentx.check = true := by decide +kernel

def planAAS_12 : Plan := ⟨⟨[1, 0], [2]⟩, (.signed (.row [0]) (.signed (.add (.ord (.row [15]) (.add (.row [9]) (.row [3]))) (.row [1])) (.ord (.row [17]) (.add (.row [5]) (.row [11]))) (.row [13])) (.ord (.ord (.row [14]) (.add (.add (.row [7]) (.row [10])) (.row [12]))) (.add (.row [6]) (.row [2]))))⟩
theorem planAAS_12_ok : planAAS_12.check = true := by decide +kernel

def planP3 : Plan := ⟨⟨[], [3, 2, 1, 0, 0, 0, 0, 0]⟩, (.ord (.ord (.ord (.row [95, 111, 175, 183, 215]) (.add (.row [254]) (.row [31, 55, 103, 143, 199]))) (.add (.ord (.row [253]) (.row [92, 108, 172, 180, 212])) (.row [30, 54, 102, 142, 198]))) (.add (.ord (.ord (.row [251]) (.row [89, 105, 169, 177, 209])) (.add (.ord (.row [90, 106, 170, 178, 210]) (.row [248])) (.row [25, 49, 97, 137, 193]))) (.row [28, 52, 100, 140, 196])))⟩
theorem planP3_ok : planP3.check = true := by decide +kernel

def planR2 : Plan := ⟨⟨[], [3, 2, 1, 1, 1, 1, 1, 0, 0]⟩, (.ord (.ord (.ord (.row [491, 475, 471, 439, 431]) (.add (.row [227, 199, 179, 155, 143]) (.ord (.row [383]) (.add (.row [355, 327, 307, 283, 271]) (.row [107, 91, 87, 55, 47]))))) (.add (.ord (.row [498, 486, 462, 442, 414]) (.add (.row [338, 330, 298, 294, 278]) (.ord (.row [254]) (.add (.row [210, 202, 170, 166, 150]) (.row [114, 102, 78, 58, 30]))))) (.ord (.add (.row [259, 131]) (.row [67, 35, 19, 11, 7])) (.row [3])))) (.add (.ord (.ord (.row [497, 485, 461, 441, 413]) (.add (.row [337, 329, 297, 293, 277]) (.ord (.row [253]) (.add (.row [209, 201, 169, 165, 149]) (.row [113, 101, 77, 57, 29]))))) (.ord (.row [488, 472, 468, 436, 428]) (.add (.row [224, 196, 176, 152, 140]) (.ord (.row [380]) (.add (.row [352, 324, 304, 280, 268]) (.row [104, 88, 84, 52, 44])))))) (.ord (.add (.row [258, 130]) (.row [66, 34, 18, 10, 6])) (.row [2]))))⟩
theorem planR2_ok : planR2.check = true := by decide +kernel

def planflip21 : Plan := ⟨⟨[0], [1, 1]⟩, (.signed (.row [0]) (.ord (.ord (.row [11]) (.row [4])) (.add (.row [3]) (.ord (.row [7]) (.add (.row [6]) (.row [2]))))) (.ord (.ord (.row [10]) (.add (.row [9]) (.row [5]))) (.ord (.row [8]) (.row [1]))))⟩
theorem planflip21_ok : planflip21.check = true := by decide +kernel

def planN : Plan := ⟨⟨[], [1, 1, 1, 1, 1, 0, 0]⟩, (.signed (.ord (.add (.row [64, 32]) (.row [16, 8, 4, 2, 1])) (.row [0])) (.ord (.row [122, 118, 117, 109, 107]) (.add (.row [56, 49, 44, 38, 35]) (.ord (.row [95]) (.add (.row [88, 81, 76, 70, 67]) (.row [26, 22, 21, 13, 11]))))) (.ord (.row [124, 121, 115, 110, 103]) (.add (.row [84, 82, 74, 73, 69]) (.ord (.row [63]) (.add (.row [52, 50, 42, 41, 37]) (.row [28, 25, 19, 14, 7]))))))⟩
theorem planN_ok : planN.check = true := by decide +kernel

def planAAS_139 : Plan := ⟨⟨[1, 0], [2]⟩, (.ord (.signed (.row [10]) (.row [16]) (.row [13])) (.ord (.add (.signed (.row [9]) (.row [15]) (.row [12])) (.signed (.row [2]) (.row [5]) (.row [8]))) (.signed (.row [0]) (.row [6]) (.row [3]))))⟩
theorem planAAS_139_ok : planAAS_139.check = true := by decide +kernel

def plansq : Plan := ⟨⟨[0], [1]⟩, (.signed (.row [0]) (.ord (.row [5]) (.add (.row [3]) (.row [1]))) (.ord (.row [4]) (.row [2])))⟩
theorem plansq_ok : plansq.check = true := by decide +kernel

def planflip20 : Plan := ⟨⟨[0], [1, 1]⟩, (.signed (.row [0]) (.ord (.ord (.row [10]) (.row [5])) (.add (.row [3]) (.ord (.row [8]) (.add (.row [6]) (.row [1]))))) (.ord (.ord (.row [11]) (.add (.row [9]) (.row [4]))) (.ord (.row [7]) (.row [2]))))⟩
theorem planflip20_ok : planflip20.check = true := by decide +kernel

def plant320 : Plan := ⟨⟨[], [2, 1, 0, 0, 0, 0, 0, 0]⟩, (.ord (.ord (.signed (.row [131, 67, 35, 19, 11, 7]) (.ord (.row [255]) (.row [227, 211, 171, 91, 59, 103, 151, 55, 143, 79])) (.row [31, 47, 87, 167, 199, 155, 107, 203, 115, 179])) (.add (.ord (.signed (.row [194, 162, 146, 138, 134]) (.row [158, 206, 230, 242, 186]) (.row [174, 214, 234, 182, 218])) (.ord (.ord (.ord (.row [122, 118]) (.row [110])) (.add (.row [98]) (.ord (.row [94]) (.row [82, 74, 70])))) (.ord (.row [50, 26, 14, 38]) (.row [42, 22])))) (.row [3]))) (.add (.ord (.ord (.signed (.row [193, 161, 145, 137, 133]) (.row [157, 205, 229, 241, 185]) (.row [173, 213, 233, 181, 217])) (.ord (.ord (.ord (.row [121, 117]) (.row [109])) (.add (.row [97]) (.ord (.row [93]) (.row [81, 73, 69])))) (.ord (.row [49, 25, 13, 37]) (.row [41, 21])))) (.signed (.row [128, 64, 32, 16, 8, 4]) (.ord (.row [252]) (.row [224, 208, 168, 88, 56, 100, 148, 52, 140, 76])) (.row [28, 44, 84, 164, 196, 152, 104, 200, 112, 176]))) (.row [2])))⟩
theorem plant320_ok : plant320.check = true := by decide +kernel

def planAAS_126 : Plan := ⟨⟨[1, 0], [2]⟩, (.signed (.ord (.ord (.add (.row [11]) (.row [12])) (.row [9])) (.ord (.add (.row [2]) (.row [3])) (.row [0]))) (.ord (.row [17]) (.row [8])) (.ord (.row [13]) (.row [4])))⟩
theorem planAAS_126_ok : planAAS_126.check = true := by decide +kernel

def plantx0 : Plan := ⟨⟨[1, 0], [2]⟩, (.signed (.row [0]) (.ord (.ord (.row [14]) (.add (.add (.row [10]) (.row [12])) (.row [7]))) (.add (.row [2]) (.row [6]))) (.ord (.row [13]) (.ord (.add (.row [11]) (.row [15])) (.add (.row [9]) (.ord (.row [8]) (.add (.row [1]) (.row [3])))))))⟩
theorem plantx0_ok : plantx0.check = true := by decide +kernel

def plansqf : Plan := ⟨⟨[0], [1]⟩, (.signed (.row [0]) (.ord (.row [4]) (.add (.row [3]) (.row [2]))) (.ord (.row [5]) (.row [1])))⟩
theorem plansqf_ok : plansqf.check = true := by decide +kernel

def planAASS_1_24 : Plan := ⟨⟨[1, 0], [3, 2]⟩, (.ord (.ord (.row [31]) (.ord (.add (.row [25]) (.row [28])) (.row [19]))) (.ord (.ord (.add (.row [30]) (.row [14])) (.row [12])) (.ord (.add (.add (.ord (.add (.row [24]) (.row [27])) (.row [18])) (.row [8])) (.row [11])) (.add (.row [9]) (.row [6])))))⟩
theorem planAASS_1_24_ok : planAASS_1_24.check = true := by decide +kernel

def planP2 : Plan := ⟨⟨[], [2, 1, 0, 0, 0, 0, 0]⟩, (.ord (.ord (.row [47, 55, 87, 91, 107]) (.add (.row [126]) (.row [15, 27, 51, 71, 99]))) (.add (.ord (.row [125]) (.row [44, 52, 84, 88, 104])) (.row [14, 26, 50, 70, 98])))⟩
theorem planP2_ok : planP2.check = true := by decide +kernel

def planAAS_46 : Plan := ⟨⟨[1, 0], [2]⟩, (.ord (.signed (.row [12]) (.row [14]) (.row [13])) (.signed (.ord (.add (.row [9]) (.row [6])) (.row [0])) (.ord (.add (.row [7]) (.row [10])) (.row [1])) (.ord (.add (.row [8]) (.row [11])) (.row [2]))))⟩
theorem planAAS_46_ok : planAAS_46.check = true := by decide +kernel

def planpent : Plan := ⟨⟨[], [0, 0, 0, 0, 0]⟩, (.signed (.row [3, 6, 12, 17, 24]) (.row [11, 13, 21, 22, 26]) (.row [31]))⟩
theorem planpent_ok : planpent.check = true := by decide +kernel

def planthree : Plan := ⟨⟨[], [2, 1, 0]⟩, (.ord (.add (.row [5]) (.row [6])) (.add (.row [4]) (.row [3])))⟩
theorem planthree_ok : planthree.check = true := by decide +kernel

def plant310 : Plan := ⟨⟨[], [1, 0, 0, 0, 0, 0, 0]⟩, (.ord (.signed (.row [65, 33, 17, 9, 5, 3]) (.ord (.row [127]) (.row [113, 105, 85, 45, 29, 51, 75, 27, 71, 39])) (.row [15, 23, 43, 83, 99, 77, 53, 101, 57, 89])) (.add (.ord (.signed (.row [96, 80, 72, 68, 66]) (.row [78, 102, 114, 120, 92]) (.row [86, 106, 116, 90, 108])) (.ord (.ord (.ord (.row [60, 58]) (.row [54])) (.add (.row [48]) (.ord (.row [46]) (.row [40, 36, 34])))) (.ord (.row [24, 12, 6, 18]) (.row [20, 10])))) (.row [1])))⟩
theorem plant310_ok : plant310.check = true := by decide +kernel

def plansix : Plan := ⟨⟨[], [0, 0, 0, 0, 0, 0]⟩, (.signed (.ord (.row [1, 2, 4, 8, 16, 32]) (.row [0])) (.ord (.row [63]) (.row [7, 11, 21, 26, 28, 38, 41, 44, 49, 50])) (.row [56, 52, 42, 37, 35, 25, 22, 19, 14, 13]))⟩
theorem plansix_ok : plansix.check = true := by decide +kernel

def planbalx : Plan := ⟨⟨[], [1, 0, 0, 0, 0, 0]⟩, (.signed (.ord (.add (.row [1]) (.row [2, 4, 8, 16, 32])) (.row [0])) (.ord (.row [63]) (.add (.row [7, 11, 21, 41, 49]) (.row [26, 28, 38, 44, 50]))) (.add (.row [56, 52, 42, 22, 14]) (.row [37, 35, 25, 19, 13])))⟩
theorem planbalx_ok : planbalx.check = true := by decide +kernel

end Shannon.Complete.Profiles
