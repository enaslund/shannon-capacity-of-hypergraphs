module

public import Shannon.SunShort
public import Shannon.FlowerMoves
import Mathlib.Tactic.Eval
meta import Shannon.SunShort
meta import Shannon.FlowerMoves

@[expose] public section

/-!
# Comparisons on small products

Each plan names its alphabets, a quotient tree and a proof that all
its readings are permitted. The leaf digits and gate numbers are
explained in `FlowerMoves`.
-/

namespace Shannon.Flower.Wide.Certificate
open Tangent (Bill)

set_option maxRecDepth 65536
set_option maxHeartbeats 175000000

namespace Plans

def plan1 : BoxPlan :=
  ⟨[.tri,.bin,.bin],
    (.pair true 4
      (.pair true 2
        (.pair true 0 (.leaf 0x1) (.pair false 0 (.leaf 0xa) (.leaf 0x0)))
        (.pair false 0 (.pair true 1 (.leaf 0x42) (.leaf 0x49)) (.leaf 0x8)))
      (.pair true 3 (.leaf 0x40) (.leaf 0x48))),
    by decide +kernel⟩

def plan2 : BoxPlan :=
  ⟨[.line,.bin,.bin,.bin,.bin,.bin],
    (.pair true 5
      (.pair true 4
        (.pair true 3
          (.pair true 2
            (.pair true 1
              (.pair true 0
                (.pair false 0 (.leaf 0x2490a) (.leaf 0x901))
                (.pair false 0 (.leaf 0x24800) (.leaf 0x909)))
              (.pair false 0 (.leaf 0x24808) (.leaf 0x8901)))
            (.pair false 0 (.leaf 0x24040) (.leaf 0x8909)))
          (.pair false 0 (.leaf 0x24048) (.leaf 0x21901)))
        (.pair false 0 (.leaf 0x24240) (.leaf 0x21909)))
      (.leaf 0x24248)),
    by decide +kernel⟩

def plan3 : BoxPlan :=
  ⟨[.tri,.bin],
    (.tri 2
      (.leaf 0x8)
      (.pair true 0 (.leaf 0x2) (.pair false 0 (.leaf 0x0) (.leaf 0x9)))
      (.pair true 1 (.leaf 0x1) (.leaf 0xa))),
    by decide +kernel⟩

def plan4 : BoxPlan :=
  ⟨[.corner,.bin,.bin,.bin],
    (.pair true 4
      (.leaf 0x903)
      (.pair true 3
        (.pair true 2
          (.pair true 1
            (.pair true 0
              (.pair false 0 (.leaf 0x101) (.leaf 0x90a))
              (.pair false 0 (.leaf 0x800) (.leaf 0x109)))
            (.pair false 0 (.leaf 0x301) (.leaf 0x808)))
          (.pair false 0 (.leaf 0x840) (.leaf 0x309)))
        (.leaf 0x848))),
    by decide +kernel⟩

def plan5 : BoxPlan :=
  ⟨[.tri,.bin],
    (.pair true 1 (.leaf 0x1) (.pair true 0 (.pair false 0 (.leaf 0x0) (.leaf 0xa)) (.leaf 0x8))),
    by decide +kernel⟩

def plan6 : BoxPlan :=
  ⟨[.corner,.bin,.bin,.bin,.bin,.bin,.bin],
    (.pair true 12
      (.pair true 3
        (.pair true 2
          (.pair true 1
            (.pair true 0
              (.pair false 0 (.leaf 0x121803) (.leaf 0x2080b))
              (.pair false 0 (.leaf 0x100843) (.leaf 0x2180b)))
            (.pair false 0 (.leaf 0x101843) (.leaf 0x6080b)))
          (.pair false 0 (.leaf 0x108843) (.leaf 0x6180b)))
        (.leaf 0x109843))
      (.pair true 11
        (.pair true 6
          (.pair true 4
            (.pair false 0 (.leaf 0x124000) (.leaf 0x124801))
            (.pair false 0 (.pair false 0 (.leaf 0x124008) (.leaf 0x124841)) (.leaf 0x12484a)))
          (.pair false 0 (.pair true 5 (.leaf 0x124040) (.leaf 0x124048)) (.leaf 0x124809)))
        (.pair false 0
          (.pair true 10
            (.pair true 9
              (.pair true 8
                (.pair true 7
                  (.pair false 0 (.leaf 0x121200) (.leaf 0x20208))
                  (.pair false 0 (.leaf 0x100240) (.leaf 0x21208)))
                (.pair false 0 (.leaf 0x101240) (.leaf 0x60208)))
              (.pair false 0 (.leaf 0x108240) (.leaf 0x61208)))
            (.leaf 0x109240))
          (.leaf 0x124849)))),
    by decide +kernel⟩

def plan7 : BoxPlan :=
  ⟨[.corner,.bin,.bin,.bin,.bin,.bin,.bin,.bin],
    (.pair true 14
      (.pair true 4
        (.pair true 3
          (.pair true 2
            (.pair true 1
              (.pair true 0
                (.pair false 0 (.leaf 0x921803) (.leaf 0x2080b))
                (.pair false 0 (.leaf 0x900843) (.leaf 0x2180b)))
              (.pair false 0 (.leaf 0x901843) (.leaf 0x22080b)))
            (.pair false 0 (.leaf 0x908843) (.leaf 0x22180b)))
          (.pair false 0 (.leaf 0x909843) (.leaf 0x86080b)))
        (.leaf 0x86180b))
      (.pair true 13
        (.pair true 7
          (.pair true 5
            (.pair false 0 (.leaf 0x924000) (.leaf 0x924801))
            (.pair false 0 (.pair false 0 (.leaf 0x924008) (.leaf 0x924841)) (.leaf 0x92484a)))
          (.pair false 0 (.pair true 6 (.leaf 0x924040) (.leaf 0x924048)) (.leaf 0x924809)))
        (.pair false 0
          (.pair true 12
            (.pair true 11
              (.pair true 10
                (.pair true 9
                  (.pair true 8
                    (.pair false 0 (.leaf 0x921200) (.leaf 0x20208))
                    (.pair false 0 (.leaf 0x900240) (.leaf 0x21208)))
                  (.pair false 0 (.leaf 0x901240) (.leaf 0x220208)))
                (.pair false 0 (.leaf 0x908240) (.leaf 0x221208)))
              (.pair false 0 (.leaf 0x909240) (.leaf 0x860208)))
            (.leaf 0x861208))
          (.leaf 0x924849)))),
    by decide +kernel⟩

def plan8 : BoxPlan :=
  ⟨[.tri,.tri],
    (.pair true 1 (.tri 0 (.pair false 0 (.leaf 0x2) (.leaf 0x10)) (.leaf 0xa) (.leaf 0x11)) (.leaf 0x0)),
    by decide +kernel⟩

def plan9 : BoxPlan :=
  ⟨[.tri,.bin,.bin,.bin],
    (.pair true 7
      (.pair true 6
        (.pair true 2
          (.pair true 0 (.leaf 0x1) (.pair false 0 (.leaf 0x0) (.leaf 0xa)))
          (.pair false 0 (.leaf 0x8) (.pair true 1 (.leaf 0x202) (.leaf 0x209))))
        (.pair true 5
          (.pair true 3 (.leaf 0x42) (.leaf 0x241))
          (.pair true 4 (.leaf 0x49) (.leaf 0x24a))))
      (.leaf 0x248)),
    by decide +kernel⟩

def plan10 : BoxPlan :=
  ⟨[.tri,.bin],
    (.tri 2
      (.leaf 0x8)
      (.pair true 0 (.leaf 0x1) (.leaf 0xa))
      (.pair true 1 (.leaf 0x2) (.pair false 0 (.leaf 0x0) (.leaf 0x9)))),
    by decide +kernel⟩

def plan11 : BoxPlan :=
  ⟨[.tri,.tri],
    (.pair true 1 (.tri 0 (.pair false 0 (.leaf 0x2) (.leaf 0x10)) (.leaf 0x11) (.leaf 0xa)) (.leaf 0x0)),
    by decide +kernel⟩

def plan12 : BoxPlan :=
  ⟨[.line,.bin,.bin,.bin],
    (.pair true 3
      (.pair true 2
        (.pair true 1
          (.pair true 0
            (.pair false 0 (.leaf 0x90a) (.leaf 0x101))
            (.pair false 0 (.leaf 0x800) (.leaf 0x109)))
          (.pair false 0 (.leaf 0x808) (.leaf 0x301)))
        (.pair false 0 (.leaf 0x840) (.leaf 0x309)))
      (.leaf 0x848)),
    by decide +kernel⟩

def plan13 : BoxPlan :=
  ⟨[.bin,.corner,.bin],
    (.pair true 8
      (.pair true 1 (.pair true 0 (.leaf 0x18) (.leaf 0x19)) (.leaf 0x58))
      (.tri 7
        (.leaf 0x49)
        (.pair true 4
          (.pair true 2
            (.pair false 0 (.leaf 0x0) (.leaf 0x8))
            (.pair false 0 (.pair false 0 (.leaf 0x48) (.leaf 0x1)) (.leaf 0x51)))
          (.pair false 0 (.pair true 3 (.leaf 0x40) (.leaf 0x41)) (.leaf 0x9)))
        (.pair true 6 (.pair true 5 (.leaf 0x0) (.leaf 0x1)) (.leaf 0x40)))),
    by decide +kernel⟩

def plan14 : BoxPlan :=
  ⟨[.tri,.tri,.bin],
    (.pair true 3
      (.pair true 1
        (.leaf 0x9)
        (.pair false 0 (.leaf 0x10) (.pair true 0 (.pair false 0 (.leaf 0x1) (.leaf 0x52)) (.leaf 0x41))))
      (.pair true 2 (.pair false 0 (.leaf 0x0) (.leaf 0x48)) (.leaf 0x40))),
    by decide +kernel⟩

def plan15 : BoxPlan :=
  ⟨[.tri,.tri,.bin],
    (.tri 5
      (.pair true 2
        (.pair true 1 (.tri 0 (.leaf 0x0) (.leaf 0x10) (.leaf 0x8)) (.leaf 0x50))
        (.leaf 0x40))
      (.pair true 3 (.leaf 0x11) (.pair false 0 (.leaf 0x49) (.leaf 0x1)))
      (.pair true 4 (.leaf 0x12) (.pair false 0 (.leaf 0x4a) (.leaf 0x2)))),
    by decide +kernel⟩

def plan16 : BoxPlan :=
  ⟨[.tri,.tri,.bin,.bin],
    (.pair true 4
      (.pair true 2
        (.pair true 0 (.leaf 0x9) (.pair false 0 (.leaf 0x52) (.pair false 0 (.leaf 0x8) (.leaf 0x2))))
        (.pair false 0
          (.pair true 1 (.leaf 0x212) (.leaf 0x249))
          (.pair false 0 (.leaf 0x48) (.leaf 0x42))))
      (.pair true 3
        (.pair false 0 (.leaf 0x208) (.leaf 0x202))
        (.pair false 0 (.leaf 0x248) (.leaf 0x242)))),
    by decide +kernel⟩

def plan17 : BoxPlan :=
  ⟨[.line,.bin,.bin,.bin,.bin,.bin,.bin],
    (.pair true 6
      (.pair true 5
        (.pair true 4
          (.pair true 3
            (.pair true 2
              (.pair true 1
                (.pair true 0
                  (.pair false 0 (.leaf 0x12490a) (.leaf 0x100901))
                  (.pair false 0 (.leaf 0x124000) (.leaf 0x100909)))
                (.pair false 0 (.leaf 0x124008) (.leaf 0x108901)))
              (.pair false 0 (.leaf 0x124200) (.leaf 0x108909)))
            (.pair false 0 (.leaf 0x124208) (.leaf 0x21901)))
          (.pair false 0 (.leaf 0x124840) (.leaf 0x21909)))
        (.pair false 0 (.leaf 0x124848) (.leaf 0x61901)))
      (.leaf 0x61909)),
    by decide +kernel⟩

def plan18 : BoxPlan :=
  ⟨[.tri,.bin,.bin],
    (.pair true 3
      (.pair true 2
        (.pair true 0 (.leaf 0x1) (.pair false 0 (.leaf 0xa) (.leaf 0x0)))
        (.pair false 0 (.pair true 1 (.leaf 0x42) (.leaf 0x49)) (.leaf 0x8)))
      (.leaf 0x60)),
    by decide +kernel⟩

def plan19 : BoxPlan :=
  ⟨[.tri,.tri],
    (.tri 2
      (.leaf 0x0)
      (.tri 0 (.pair false 0 (.leaf 0x1) (.leaf 0x8)) (.leaf 0xa) (.leaf 0x11))
      (.quad 1 (.leaf 0x2) (.leaf 0x10) (.leaf 0x12) (.leaf 0x9))),
    by decide +kernel⟩

end Plans
open Plans

namespace Products

def rows : List (ℕ × Move) := [
  (1391898647157660, ⟨plan1, 0x1cc6029a, 0x1680003a0000378000b4⟩),
  (83596935922871, ⟨plan2, 0x6f2c46c1ccc49f8, 0xda0002e6000544000378000b1⟩),
  (30734387703475, ⟨plan3, 0x3faec, 0xa6800040800081⟩),
  (83348306778609, ⟨plan4, 0x5d9b087941, 0x6800000000041c00028000111⟩),
  (16352624119878, ⟨plan5, 0x4ab74, 0x5e000164⟩),
  (16767587690508, ⟨plan6, 0x178858926b9d61a970,
    0xa60001b20001940002800010f00025c00059c0001b8000f90000ca0001400008780012e⟩),
  (72245219145212, ⟨plan7, 0x5e2445d8b64294467210,
    0xfc000438000000000ca0001400008a8000c4000166000340000c70000000000ca0001400008a8000c4⟩),
  (15575110017613540, ⟨plan8, 0xc1b07, 0x306⟩),
  (2662653231927382, ⟨plan1, 0x1cc652cc, 0x1980003a00005a0000cc⟩),
  (1718320666568158, ⟨plan9, 0x5d9b086b6a, 0x5180010d0000a00002f400051800109⟩),
  (1302578099779203, ⟨plan1, 0x1cc72acc, 0x1ce0003a0000648000c9⟩),
  (124372119319336, ⟨plan4, 0x8997690239, 0x5f0002480002f4000878000c4⟩),
  (233351561170142, ⟨plan4, 0x9389c589f7, 0x3f0002480001400008a80012e⟩),
  (1287910872482274816, ⟨plan10, 0xa063, 0x1880000b000016⟩),
  (52469409947992, ⟨plan6, 0x196271884294443a3a,
    0x6000010e000194000280001310001880002cc0004480012a0000ca000140000988000c4⟩),
  (61480117961738, ⟨plan4, 0x82a44aaaf1, 0x230000000004900009680013e⟩),
  (39150052769442, ⟨plan4, 0x5d8c6c3b09, 0x3c0000000004b40005e800159⟩),
  (49275126925624, ⟨plan7, 0x472442707e4291035270,
    0x284000438000000000ca0001400009880012e0002440001b0000318000000000ca0001400009880012e⟩),
  (2490835647688024, ⟨plan11, 0xa9ea6, 0x2a6⟩),
  (138351948982437, ⟨plan1, 0x2986029a, 0x168000544000378000b4⟩),
  (168030617841443, ⟨plan7, 0x659b05d9327c22430a82,
    0x2440007d0000000000ca0001400008480009b00016600018c000cf0000000000ca0001400008480009b⟩),
  (134288376133362, ⟨plan6, 0x12e5d8b6428b81aa22,
    0x7a00010e000194000280001090001880001c80001b8000630000ca000140000848000c4⟩),
  (2192157346840, ⟨plan12, 0x591cc6cace, 0x2c80005440007f800081⟩),
  (15296277777978, ⟨plan4, 0x859b08c97b, 0x290000000005cc0005e80016f⟩),
  (26875682616104, ⟨plan4, 0x939762e1f7, 0x3f0002480001400008a80012e⟩),
  (682939075080, ⟨plan13, 0x218cd8da, 0x2900054c000338000378000e70000de0004cc0006700006f⟩),
  (54946848144768, ⟨plan7, 0x4b9b05d8b6b09621aa20,
    0x980006c8000000000ca000140000988000c40000e40000dc000350000000000ca000140000988000c4⟩),
  (1460618321966940, ⟨plan6, 0x12e5d892429103521c,
    0x5b00010e0001940002800013100025c0004880003600006a0000ca0001400009880012e⟩),
  (2969918856567878, ⟨plan14, 0x176a9aa6, 0x49000028000124⟩),
  (460159131263778, ⟨plan14, 0x9ca9aa6, 0x49000074000124⟩),
  (5717132389074541, ⟨plan1, 0x1ae36b70, 0xde0003640006c0000d8⟩),
  (209006045374379, ⟨plan6, 0x178270b66b91099970,
    0x8d0001b2000194000280000cd0001880005bc000c38000bb0000ca000140000668000c4⟩),
  (207262448582471, ⟨plan1, 0x1ae7eadc, 0x1fe0003640007b8000f7⟩),
  (3900586755209814, ⟨plan15, 0x216c1f69, 0x1b480010d00021a0000000008680034e⟩),
  (16266348982172226, ⟨plan1, 0x1cc6dacc, 0x1ba0003a00005a0000cc⟩),
  (509638554113105, ⟨plan7, 0x4ba0a2707e850e01aabc,
    0x10c000a680012400020e000140000988000c40000e40000dc0003500012400020e000140000988000c4⟩),
  (1837088401137060, ⟨plan16, 0x731bc022cc, 0x1c00003a0000660000dd⟩),
  (666958702751909248, ⟨plan3, 0xa0ae, 0x2b80000b000016⟩),
  (387281228141495, ⟨plan6, 0x12e27132850b83423c,
    0x3200029a000194000280001310001880002cc000350000630000ca000140000988000c4⟩),
  (389083837791987, ⟨plan4, 0x27280382b3, 0x29000000000508000740000b3⟩),
  (179513612191494, ⟨plan7, 0x470c6270d4821101aab0,
    0x16c000b10000da0000ca0001400008780012e0001da0000dc000318000da0000ca0001400008780012e⟩),
  (540539663805677, ⟨plan7, 0x4b8c6270b6a58b81a982,
    0xa4000b18000da0000ca000140000848000c40001660000dc000350000da0000ca000140000848000c4⟩),
  (2117810773272300, ⟨plan7, 0x470c62707e5b8e01a930,
    0x2340005c8000da0000ca000140000878000c40001da0000dc0007a0000da0000ca000140000878000c4⟩),
  (403564886656777, ⟨plan6, 0x11c27188428b830a22,
    0x7a00010e0001940002800010f0001880002cc000318001270000ca000140000878000c4⟩),
  (362306947887143, ⟨plan7, 0x4b8c6270b66b8b81aa20,
    0x980006c8000da0000ca000140000848000c40001660000dc000448000da0000ca000140000848000c4⟩),
  (1214964227174308, ⟨plan6, 0x1962707e5b8b81f930,
    0x8d00017200019400028000128000188000228000208000630000ca000140000940000c4⟩),
  (634698613556288, ⟨plan8, 0xbbaef, 0x2dc⟩),
  (25927519048329, ⟨plan4, 0x732802e28f, 0x3e000000000508000a880013c⟩),
  (3913219727164014, ⟨plan11, 0xa2688, 0x2a6⟩),
  (227772000607931, ⟨plan7, 0x4b8c62707e428e035130,
    0x298000438000da0000ca0001400009880012e0002440001b0000318000da0000ca0001400009880012e⟩),
  (18770534409469, ⟨plan7, 0x4b8c6271847727430ac8,
    0x2b8000780000da0000ca0001400009880009b00016600018c000c70000da0000ca0001400009880009b⟩),
  (300568745888466, ⟨plan4, 0x85a56440b1, 0x230000000004b40005e800072⟩),
  (50293111102938, ⟨plan6, 0x16a2707e6b9d69c970,
    0x8d0001b20001940002800009900025c0005bc0009d80019a0000ca0001400004c80012e⟩),
  (6918424073201, ⟨plan6, 0x196271847722430a38,
    0x600001e0000194000280001090001360002cc0003180016a0000ca0001400008480009b⟩),
  (118350768269614, ⟨plan4, 0x5da563820d, 0x290000000004b400028000072⟩),
  (31904881573975, ⟨plan6, 0x12e5d87e5b96235130,
    0x8d00017200019400028000109000188000228000360000630000ca000140000848000c4⟩),
  (162577241725394, ⟨plan6, 0x12e5d8b6428b81aa12,
    0x7500010e000194000280001090001880001c80001b8000630000ca000140000848000c4⟩),
  (65882826744784, ⟨plan7, 0x5e0c627132730b880276,
    0x98000a70000da0000ca000140000948000c4000166000408000a58000da0000ca000140000948000c4⟩),
  (52575719064211, ⟨plan17, 0x1b076280a60c6bf1f8, 0x650002840005440005a0000b1⟩),
  (139498904659771, ⟨plan4, 0x273264420d, 0x2900000000050800028000072⟩),
  (138156693814159, ⟨plan6, 0x1965d988429441aa3a,
    0x6000010e000194000280001090001880001c80001b8001c20000ca000140000848000c4⟩),
  (47721154944869, ⟨plan4, 0x27256b294f, 0x750000000004b400074000157⟩),
  (100777909558336, ⟨plan7, 0x470c6271324294467210,
    0xfc000438000da0000ca0001400008a8000c4000166000340000c70000da0000ca0001400008a8000c4⟩),
  (110130064970085, ⟨plan7, 0x450c627132730b880290,
    0x158000a70000da0000ca000140000668000c4000166000408000bb8000da0000ca000140000668000c4⟩),
  (13958612168812, ⟨plan7, 0x470c6271325b9b29a9fe,
    0x1ec0005c8000da0000ca000140000878000c40001660003e4000bb8000da0000ca000140000878000c4⟩),
  (46462207580296, ⟨plan6, 0x11c27188428b830a12,
    0x7500010e0001940002800010f0001880002cc000318001270000ca000140000878000c4⟩),
  (219042861534939, ⟨plan7, 0x470c65d892821101f93a,
    0x16c000830000da0000ca0001400009880012e000244000104000290000da0000ca0001400009880012e⟩),
  (10366636549088206, ⟨plan3, 0x6e2f6, 0xbd80006f00015c⟩),
  (2531323797970912, ⟨plan3, 0x4d345, 0x10000004e00009c⟩),
  (8939249813122245, ⟨plan3, 0x29a36, 0x8d80002a800055⟩),
  (143495592886454, ⟨plan3, 0x83b67, 0xa9800038800104⟩),
  (4346516468525122, ⟨plan18, 0x2565bb44, 0x4b40005c8000b9⟩),
  (36988500806721648, ⟨plan3, 0xa834f, 0x1000000a9000152⟩),
  (18732162675746424, ⟨plan3, 0x272c7, 0x100000028000050⟩),
  (3204012815669267968, ⟨plan3, 0xa0c4, 0x31000090800016⟩),
  (944162640377676800, ⟨plan3, 0x8f902, 0x40800090800121⟩),
  (1893820291505317120, ⟨plan3, 0xa1b4, 0x6d00000b000016⟩),
  (19389861287, ⟨plan3, 0x8fba2, 0xf1000090800016⟩),
  (89745650961841, ⟨plan3, 0xa152, 0x6a80000b000016⟩),
  (2097569161775992576, ⟨plan3, 0xa036, 0xd80000b000016⟩),
  (459183129061972864, ⟨plan3, 0xa02a, 0xa80000b000016⟩),
  (188216617751820096, ⟨plan3, 0xa32a, 0xca80000b000016⟩),
  (217208036784360960, ⟨plan3, 0xa27c, 0x9f00000b000016⟩),
  (1433213484023421696, ⟨plan3, 0xa02c, 0xb00000b000016⟩),
  (3471418689272, ⟨plan3, 0xa2f8, 0xbe00000b000016⟩),
  (111197509941957856, ⟨plan3, 0x8fb76, 0xdd800090800121⟩),
  (10393463299034668, ⟨plan18, 0x9c8b008, 0x1400008c000118⟩),
  (9532169304261406720, ⟨plan3, 0xa156, 0x5580000b000016⟩),
  (263085910466657920, ⟨plan3, 0xa03f, 0xfc0000b000016⟩),
  (21539168346724404, ⟨plan3, 0xa27d, 0x9f40000b000016⟩),
  (2720687580555052, ⟨plan18, 0x29e6529a, 0x544000610000c2⟩),
  (1412857054054223, ⟨plan18, 0x29e652ee, 0x544000610000c2⟩),
  (333379480001635, ⟨plan19, 0xdd3a1, 0x100003e92000374⟩),
  (2299647493455806720, ⟨plan3, 0xa022, 0x880000b000016⟩),
  (1690481653943286, ⟨plan3, 0x8fad8, 0x55800090800016⟩),
  (699519030875113, ⟨plan3, 0xa038, 0x1000000b000016⟩),
  (25988604727283752, ⟨plan3, 0xa096, 0x2580000b000016⟩),
  (133610043962242, ⟨plan19, 0x9f27c, 0x1900020680027c⟩),
  (129825719748735, ⟨plan3, 0xa1ab, 0xf40000b000016⟩),
  (153837007003236, ⟨plan6, 0x16a2707e6b9d667170,
    0xa60001b20001940002800009900025c00046c0009d80018a0000ca0001400004c80012e⟩),
  (2364618593975339, ⟨plan18, 0x1dca1adc, 0x3c0000be000144⟩),
  (2777002088756643, ⟨plan18, 0x29e652ee, 0x430000610000c2⟩),
  (4773825875834485, ⟨plan1, 0x2986029a, 0x168000538000378000b4⟩),
  (155821350974647, ⟨plan7, 0x4b8c65d892821101f93a,
    0x16c000b10000da0000ca0001400008480012e000244000104000290000da0000ca0001400008480012e⟩),
  (1172164990485143552, ⟨plan3, 0xa12c, 0x4b00000b000016⟩),
  (1124513800507934080, ⟨plan3, 0xa300, 0xc000000b000016⟩),
  (250476326478680896, ⟨plan3, 0xa0d8, 0x3600000b000016⟩),
  (119450784794887, ⟨plan7, 0x681b05d8b6a7a32919d4,
    0x1a0000860000000000ca0001400005f00012e0003180006cc0003e8000000000ca0001400005f00012e⟩),
  (61174681043311, ⟨plan6, 0x11c27184821b244a6e,
    0x2300020c000194000280001150001880002900004580016a0000ca0001400008a8000c4⟩),
  (5606127883959, ⟨plan4, 0x2720a5128f, 0x3e0000000004b4000a7000114⟩),
  (441064081527740, ⟨plan7, 0x4b9b05d8d4b00e01fa1c,
    0x244000b10000000000ca0001400008480012e0001da000104000350000000000ca0001400008480012e⟩),
  (42994199774741, ⟨plan4, 0x272569e14f, 0x750000000004b400074000157⟩),
  (9018086989642, ⟨plan7, 0x4720a271885b9b28a9fe,
    0x1ec0005c80012400020e000140000878000c4000166000398000d900012400020e000140000878000c4⟩),
  (164805613844031, ⟨plan6, 0x114270b685240449d4,
    0x6800029a0001940002800009900025c00059c000458000b10000ca0001400004c80012e⟩),
  (2319055556425119, ⟨plan7, 0x4b8c62707e5b96224930,
    0x2340005c8000da0000ca000140000848000c400011400012c0007a0000da0000ca000140000848000c4⟩),
  (631353390486165888, ⟨plan3, 0xa1c4, 0x7100000b000016⟩),
  (107876137776548, ⟨plan7, 0x470c627132429449a26c,
    0xb4000438000da0000ca0001400008a8000c40001660004d8000a58000da0000ca0001400008a8000c4⟩),
  (6351943662908, ⟨plan3, 0x8fa8c, 0x40800090800121⟩),
  (2534317932611936768, ⟨plan3, 0xa040, 0x1000000b000016⟩),
  (2150463990978842, ⟨plan3, 0xa2ba, 0x1000000b000016⟩),
  (114166097295184, ⟨plan3, 0x8f956, 0xb9000090800016⟩),
  (23919317910213128, ⟨plan3, 0x29af6, 0xbd800005000055⟩)]

def result : Bill := asBill (eval% asData (batch Move.price samples rows))

theorem verified : Checked samples result :=
  check Move.price samples Panel.move rows result (by decide +kernel)

end Products
end Shannon.Flower.Wide.Certificate
