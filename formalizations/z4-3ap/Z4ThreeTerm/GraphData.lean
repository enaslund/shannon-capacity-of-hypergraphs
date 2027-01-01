module

public import Z4ThreeTerm.Graphs
public import Z4ThreeTerm.Generate
import Mathlib.Tactic.Eval
meta import Z4ThreeTerm.Graphs
meta import Z4ThreeTerm.Generate

/-!
# Certificate for the auxiliary codes and the two bipartite graphs

Store the patterns, mixed words and ordered edges. Lean generates all
661 projections by breadth-first search. The kernel checks each
projection against the original edge order.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec.Numbers
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

deriving instance Lean.ToExpr for Levels

namespace Generate

/-! ## Auxiliary alphabets -/

/-- The first 264 patterns are fixed. Each of the last 78 patterns
has one wildcard, written as a star and stored as 16. -/
def marks (s : String) :=
  (s.toList.filter fun c => !c.isWhitespace).map fun c =>
    if c == '*' then 16 else
    if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def patterns := "
  0809 085e 0dd9 10b2 10b4 1806 1807 1853 1855 1857 1d83 1d85 1d87 1dd6 1dd7 20b6 20b7 2802 2804
  285e 2dde 30b9 480e 4850 4858 4859 4d8e 4dd2 4dd4 5d8e 70be 7d80 7d88 7d89 800a 8011 8015 8024
  8027 804d 8091 8095 80a4 80a7 80b8 80cd 80d2 80d6 80de 80e0 80e3 80e9 81b2 81b3 81d6 81df 82d1
  83b2 83b3 83d6 83df 84b1 84b7 84da 84dc 850b 8510 8518 851c 852b 8545 8546 8547 8593 859f 85a4
  85b3 85bf 85c9 85ca 85d7 85dd 85e9 85ea 86b1 86b7 86da 86dc 87bc 88de 89b4 89b5 89bd 89d0 89d8
  89d9 8ade 8cb0 8cb6 8cba 8cd3 8cd5 8cd7 8d8a 8d8c 8dbb 8fbb 90b2 90b4 9806 9807 985a 985c 9d8a
  9d8c 9dd6 9dd7 a0b6 a0b7 a802 a804 a851 adde b104 b105 b10d b400 b406 b40a b50b b70b b808 b811
  b815 b832 b836 b83e b844 b847 b85a b85c b860 b863 b869 b87d b891 b895 b8c4 b8c7 b8da b8fd b902
  b903 bb02 bb03 bc01 bc07 bd10 bd18 bd1c bd45 bd46 bd47 bd5b bd7b bd87 bd8d bd93 bd9f bdb3 bdbf
  bdc9 bdca bdd0 bdd1 bdd8 bde9 bdea bdf4 be01 be07 bf0c c80e c856 c85f cd81 cdd2 cdd4 d0b3 d0b5
  d0bf d0db d1d4 d1d5 d1dd d2db d4d0 d4d6 d4da d800 d801 d808 d819 d81a d824 d839 d83a d843 d84f
  d857 d85d d863 d86f d88b d895 d896 d897 d8ab d8c0 d8c8 d8cc d9d2 d9d3 dadc dbd2 dbd3 dcd1 dcd7
  dd14 dd17 dd2d dd3a dd71 dd75 dd80 dd83 dd89 dd94 dd97 ddad ddd8 dde2 dde6 ddee ddf1 ddf5 ded1
  ded7 e0b0 e0b1 e0b8 e803 e805 e80f e856 e85f ed86 ed8f edd3 edd5 eddf f0be fd86 fd8f
  018* 019* 091* 098* 0b1* 0b9* 101* 11a* 11f* 151* 16c* 173* 190* 195* 1a9* 1ab* 1bd* 1cb* 1e3*
  1f3* 1f9* 211* 2b1* 2b8* 317* 31e* 31f* 397* 39e* 39f* 416* 4b1* 518* 519* 591* 598* 641* 6c9*
  711* 731* 739* 888* 8b8* 909* 910* 915* 921* 92b* 94b* 959* 964* 971* 973* 992* 997* 9bd* 9e3*
  9f3* a99* ab8* ab9* b1a* b1c* b92* b94* bb3* bb5* c96* cb9* d1b* d2b* d4b* e31* e39* eb8* f31*
  f39* f99*"

end Generate

open Generate

def books : Books where
  single := ⟨4, 342, eval% pack 3 (List.replicate 264 0 ++ List.replicate 78 1),
    eval% pack 5 (marks patterns)⟩
  six := eval% pack 12 [
    0x000, 0x003, 0x008, 0x009, 0x00a, 0x00b, 0x00c, 0x00f, 0x018, 0x01a, 0x01b, 0x028, 0x02a,
    0x02b, 0x03a, 0x112, 0x114, 0x116, 0x117, 0x11e, 0x126, 0x132, 0x134, 0x136, 0x137, 0x13e,
    0x220, 0x223, 0x225, 0x22a, 0x22c, 0x22f, 0x300, 0x301, 0x303, 0x305, 0x309, 0x30c, 0x30d,
    0x30f, 0x311, 0x315, 0x31d, 0x321, 0x325, 0x32d, 0x335, 0x406, 0x414, 0x417, 0x424, 0x427,
    0x516, 0x522, 0x524, 0x526, 0x527, 0x52e, 0x532, 0x534, 0x536, 0x537, 0x53e, 0x610, 0x613,
    0x615, 0x61a, 0x61c, 0x61f, 0x712, 0x71e, 0x722, 0x72e, 0x804, 0x806, 0x807, 0x814, 0x817,
    0x902, 0x904, 0x907, 0x90e, 0x916, 0x926, 0x932, 0x934, 0x936, 0x937, 0x93e, 0xa30, 0xa33,
    0xa35, 0xa3a, 0xa3c, 0xa3f, 0xb02, 0xb0e, 0xb12, 0xb1e, 0xc04, 0xc06, 0xc07, 0xc24, 0xc27,
    0xd19, 0xd29, 0xd39, 0xe06, 0xf02, 0xf0e, 0xf22, 0xf2e]
  eight := eval% pack 8 ((List.range 256).filter fun n =>
    ((List.range 8).filter n.testBit).length ≤ 3)

theorem book_plain : segment books.single.inspect 0 342 := by
  iterate 4 (all_goals apply halves)
  all_goals decide +kernel

theorem book_six : segment books.pairTest 0 112 := by
  apply halves
  all_goals decide +kernel

theorem book_eight : segment books.singleTest 0 93 := by
  apply halves
  all_goals decide +kernel

theorem books_ok : books.valid :=
  ⟨⟨book_plain, by unfold Tome.richTest; decide +kernel⟩, book_six, book_eight⟩

def aux : Aux coins := books.aux books_ok

/-! ## Generating projections from the edge order

The search produces only data. The kernel checks the resulting inverse
matrix, all separation conditions and the preimages of the
required coordinate vectors using `Walk.leftTest` and `Walk.inspect`.
-/

namespace Generate

structure Path where
  distance : ℕ
  prev : ℕ
  index : ℕ
  deriving Inhabited

/-- Breadth-first search in the first m edges. Number the right vertices
starting at q. -/
def paths (G : Walk) (m root : ℕ) : Array Path := Id.run do
  let q := G.b + 1
  let mut adj : Array (List (ℕ × ℕ)) := Array.replicate (2 * q) []
  for i in [:m] do
    let u := G.atE i / q
    let v := q + G.atE i % q
    adj := adj.modify u ((v, i) :: ·)
    adj := adj.modify v ((u, i) :: ·)
  let mut seen : Array Path := Array.replicate (2 * q) default
  let mut queue := #[root]
  for j in [:2 * q] do
    if let some u := queue[j]? then
      for (v, i) in adj[u]! do
        if v != root && seen[v]!.distance == 0 then
          let p := seen[u]!
          seen := seen.set! v ⟨p.distance + 1, u, i⟩
          queue := queue.push v
  return seen

def columns (b start : ℕ) (f : ℕ → ℕ) :=
  (List.range b).map (fun j => f start ^^^ f (start + j + 1))

/-- Project a vertex to a string of initial ones of length its distance
from the new edge's left endpoint, truncated to k bits. On a shortest
path the last edge and each preceding edge differ by one basis vector. -/
def projection (G : Walk) (j : ℕ) : Levels := Id.run do
  let q := G.b + 1
  let i := 2 * G.b + 1 + j
  let y := q + G.atE i % q
  let p := paths G i (G.atE i / q)
  let k := p[y]!.distance - 1
  let cols := fun start =>
    pack k (columns G.b start (fun v => 2 ^ min k p[v]!.distance - 1))
  let mut undo := 0
  if k ≤ 8 then
    let last := G.atE p[y]!.index
    let mut v := p[y]!.prev
    for _ in [:k] do
      undo := (undo <<< 32) + (G.atE p[v]!.index <<< 16) + last
      v := p[v]!.prev
  return ⟨k, cols 0, cols q, undo⟩

def projections (G : Walk) :=
  (List.range G.r).map (projection G)

end Generate

/-! ## Affine basis recursions

For each graph on two sets of q vertices, the list contains the edge
indices qx + y. Its first 2q − 1 entries form the spanning tree. -/

def h145 : ℕ := (2 ^ 144 + 144 * 2 ^ 143) * Q - 1
theorem basis145 (a : Aux coins) : Pays (Basis 144) (h145 / (Q : ℝ)) :=
  start a (by decide) (by decide +kernel) (by decide +kernel)

def G73 : Walk := ⟨72, 512, get 16 (eval% pack 16 [
    3427, 2632, 2270, 558, 2427, 3255, 2136, 3950, 2933, 2048, 5083, 2348, 4576, 3056, 1737, 732,
    2028, 352, 5326, 1796, 2596, 4997, 172, 2706, 4744, 842, 4085, 2196, 2465, 954, 328, 2511,
    2496, 2854, 4835, 1203, 1272, 719, 3761, 3233, 1367, 1612, 1643, 1316, 1745, 5244, 24, 3098,
    3529, 1070, 1396, 4650, 4391, 468, 2825, 2389, 2915, 3749, 4159, 3483, 426, 2151, 283, 5164,
    3619, 4469, 254, 4834, 856, 4524, 4247, 2937, 3327, 246, 3085, 4915, 1123, 4918, 500, 4059,
    722, 4755, 4840, 3662, 1835, 1583, 1548, 1037, 1234, 1918, 2062, 106, 5077, 3897, 1144, 1801,
    898, 3691, 1410, 4291, 584, 4565, 3354, 4109, 2295, 935, 2749, 1870, 4753, 5000, 5320, 4332,
    647, 4443, 768, 3142, 82, 56, 3994, 3022, 4219, 4181, 2184, 3638, 2651, 979, 3369, 5158, 1000,
    3126, 3874, 566, 658, 1944, 3815, 3471, 542, 3504, 2018, 5255, 4417, 4673, 2245, 3153, 1464,
    2306, 4352, 180, 2558, 278, 1900, 1295, 2842, 5241, 3183, 4535, 4140, 1873, 1624, 5323, 926,
    3843, 2106, 3613, 2920, 3039, 8, 2858, 1486, 2393, 4675, 122, 410, 3250, 1262, 1692, 3081,
    2223, 3825, 4759, 3915, 3344, 941, 4919, 4670, 4679, 1526, 1439, 5078, 3547, 2571, 3339, 4341,
    4278, 2404, 2206, 5239, 4232, 296, 4916, 593, 1028, 3772, 795, 2696, 5163, 4045, 827, 2169,
    1178, 1390, 3500, 3647, 2748, 3671, 1380, 4451, 4999, 2084, 3720, 1774, 2541, 196, 665, 3488,
    402, 3414, 4837, 3170, 2971, 741, 550, 1198, 3948, 863, 492, 3901, 4463, 4188, 2655, 3852,
    1965, 2452, 1137, 5182, 4362, 4587, 2994, 4659, 2007, 2880, 638, 3518, 4757, 1042, 1863, 1848,
    575, 4147, 1357, 4515, 2317, 694, 3592, 5325, 649, 312, 4175, 1505, 476, 1618, 1992, 4428,
    4545, 1453, 4489, 3850, 5327, 1449, 3281, 4628, 3689, 4329, 3926, 1307, 982, 4963, 908, 2769,
    4617, 2948, 526, 3208, 98, 849, 2122, 1686, 2250, 5079, 230, 4917, 574, 64, 2439, 3652, 3043,
    917, 2069, 1322, 3793, 3987, 4841, 4310, 356, 2336, 3324, 1252, 3096, 5245, 4022, 518, 1826,
    164, 90, 3411, 755, 820, 2330, 3763, 2180, 204, 3726, 2795, 1949, 3394, 1892, 1929, 156, 1051,
    4305, 418, 813, 2461, 429, 1065, 2410, 1151, 3866, 0, 4839, 989, 2477, 4502, 1014, 1791, 1571,
    4049, 40, 868, 3601, 4114, 1819, 1589, 4532, 1907, 5328, 3939, 3216, 4422, 4758, 4134, 2217,
    2613, 4496, 386, 1229, 1727, 1476, 304, 3384, 2662, 777, 2818, 2867, 5162, 3115, 3628, 1087,
    4921, 2448, 2203, 3310, 2141, 1884, 4754, 5001, 2736, 1102, 74, 4672, 2021, 4236, 5109, 746,
    1577, 4319, 238, 5165, 1429, 889, 1007, 4678, 3458, 1725, 3187, 1116, 4193, 2892, 4607, 4998,
    1954, 4012, 1672, 1763, 4397, 4597, 4031, 2550, 2982, 2689, 3829, 1209, 188, 1377, 5243, 602,
    2609, 4458, 806, 2289, 2111, 5242, 4484, 2710, 3887, 2518, 4384, 378, 4566, 3028, 2367, 130,
    1301, 5161, 3135, 1342, 336, 1974, 4214, 4920, 629, 2967, 3468, 3068, 3305, 32, 3959, 1109,
    484, 683, 1653, 4676, 1223, 1416, 48, 1715, 270, 3574, 791, 5321, 2799, 2158, 1517, 2537, 3172,
    3712, 2059, 3599, 210, 3880, 370, 2897, 2001, 5324, 2837, 2275, 4000, 3743, 4363, 4996, 2422,
    2355, 3062, 907, 2232, 444, 4890, 2484, 3806, 2592, 1056, 1242, 4103, 3977, 3527, 3364, 3578,
    3800, 1538, 1599, 4817, 1499, 137, 2723, 3786, 2784, 4922, 3541, 1511, 3236, 4257, 3267, 2570,
    3438, 880, 1979, 1160, 5080, 3677, 1336, 3973, 4756, 3270, 676, 4637, 3111, 2280, 320, 1853,
    4836, 782, 1079, 3381, 3293, 4640, 4024, 4838, 961, 4121, 452, 1655, 4074, 1281, 2583, 1781,
    1560, 2677, 3441, 5002, 4760, 4088, 1130, 4258, 2097, 2374, 3157, 148, 3009, 460, 1630, 1752,
    4677, 712, 5160, 5003, 3564, 4208, 4269, 394, 5081, 3736, 1550, 2806, 2636, 1704, 2499, 3200,
    2954, 2038, 1935, 1810, 5246, 3399, 4554, 620, 262, 2761, 3924, 2780, 2257, 534, 1474, 4288,
    2909, 3290, 2324, 4674, 4378, 4606, 2623, 2871, 1419, 16, 1168, 2131, 5084, 1698, 2079, 5322,
    2378, 611, 3005, 4162, 5159, 222, 5082, 4068, 2674, 3453, 344, 1188, 701, 502, 2522, 1665,
    5240, 114, 1347, 2727, 1275, 3554, 4410, 972, 2989, 3698, 5036, 3221])⟩

def R73 : List ℕ := eval% inverse 144 G73.point
def list73 : List Levels := eval% projections G73
def F73 (i : ℕ) : Levels := list73[i]?.getD ⟨0, 0, 0, 0⟩

theorem valid73 : G73.valid := by decide +kernel
theorem tree73 : G73.leftTest R73 := by decide +kernel
theorem labels73 : segment (G73.inspect F73) 0 512 := by
  iterate 5 (all_goals apply halves)
  all_goals decide +kernel

def h73 : ℕ := 17726736105643440994113132410192298460979607274024776128861292195490
theorem arith73 : G73.check F73 h145 h73 := by decide +kernel
theorem basis73 (a : Aux coins) : Pays (Basis 72) (h73 / (Q : ℝ)) :=
  Walk.recurse a G73 R73 F73 h145 h73 valid73 tree73 labels73 arith73 (basis145 a)

def G37 : Walk := ⟨36, 149, get 16 (eval% pack 16 [
    912, 1, 130, 913, 495, 1195, 881, 1293, 995, 609, 760, 950, 1119, 1319, 1309, 649, 83, 197,
    799, 153, 837, 1257, 1292, 687, 1186, 577, 1091, 535, 1332, 722, 1179, 191, 456, 989, 380,
    1110, 805, 1105, 358, 988, 1254, 1015, 3, 767, 1148, 45, 1181, 510, 573, 635, 102, 843, 1043,
    1071, 1178, 320, 140, 267, 38, 383, 343, 798, 349, 570, 1029, 407, 418, 929, 1368, 228, 521,
    159, 615, 457, 229, 853, 729, 292, 472, 41, 597, 685, 311, 155, 1141, 1330, 1103, 387, 1005,
    533, 1205, 1271, 115, 1243, 193, 967, 501, 1357, 836, 761, 26, 646, 1255, 738, 425, 304, 1167,
    244, 269, 16, 421, 1129, 79, 915, 953, 874, 305, 39, 419, 445, 54, 459, 653, 1064, 608, 1216,
    92, 76, 434, 1334, 763, 1338, 673, 700, 977, 231, 1065, 559, 624, 1027, 1033, 548, 825, 345,
    168, 571, 957, 1143, 939, 494, 206, 723, 1026, 586, 1109, 254, 342, 1157, 368, 1347, 463, 178,
    877, 919, 117, 1296, 1053, 901, 875, 497, 1262, 266, 0, 152, 1140, 1102, 647, 725, 114, 777,
    839, 1281, 1081, 1331, 951, 863, 273, 190, 776, 1224, 406, 282, 787, 1233, 396, 77, 1300, 532,
    711, 1219, 1217, 235, 691, 801, 891, 1258, 1067, 539, 815, 611, 991, 7, 330, 121, 483, 749,
    381, 216, 684, 307, 64, 662])⟩

def R37 : List ℕ := eval% inverse 72 G37.point
def list37 : List Levels := eval% projections G37
def F37 (i : ℕ) : Levels := list37[i]?.getD ⟨0, 0, 0, 0⟩

theorem valid37 : G37.valid := by decide +kernel
theorem tree37 : G37.leftTest R37 := by decide +kernel
theorem labels37 : segment (G37.inspect F37) 0 149 := by
  iterate 2 (all_goals apply halves)
  all_goals decide +kernel

def h37 : ℕ := 132857010304156788986073648534035634929513989992853447212
theorem arith37 : G37.check F37 h73 h37 := by decide +kernel
theorem basis37 (a : Aux coins) : Pays (Basis 36) (h37 / (Q : ℝ)) :=
  Walk.recurse a G37 R37 F37 h73 h37 valid37 tree37 labels37 arith37 (basis73 a)

end Z4ThreeTerm.Rec.Numbers
