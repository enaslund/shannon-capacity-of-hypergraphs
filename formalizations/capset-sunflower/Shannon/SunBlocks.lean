module

public import Shannon.FlowerLayers
public import Shannon.FlowerNest
public import Shannon.SunContacts
import Mathlib.Tactic.Eval
meta import Shannon.FlowerLayers
meta import Shannon.FlowerNest
meta import Shannon.SunContacts

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Odd, layered and nested blocks -/

namespace Blocks

def records0 : List (ℕ × Layer) := [
  (344249406480966, .wide 861 1207 1577 1522 0x200200200264759e4a97706bc0b542a),
  (380838430540094, .stairs 1292 914 789 986 536 956 0x20020020026b54e859d51e00246239146618e409),
  (66715574797526, .stairs 1412 914 905 1328 294 0 0x20020020026b53eb46d71c0020022da4191c34a4),
  (257446115339956, .wide 1694 1553 1628 851 0x200200200239c60a2957702a8022553),
  (15444168614272, .wide 1694 1385 1628 851 0x200200200239c3662955c1245022553)]

def sum0 : Subtotal samples :=
  subtotal (check Layer.price samples Panel.layer records0)
    (eval% Pages.write (batch Layer.price samples records0)) (by decide +kernel)

def records1 : List (ℕ × NestPlan) := [
  (283837597782769, ⟨0x639c736fac18580b0bb9e85ed,
    0x67700070c0017280039d80010a0000e70009740001d8003470000c800015a001c6c005230004a000043e000bc0000910001b8000004000618003890002b4000cd800016800091000237⟩),
  (741748430421301, ⟨0x579af37e75d8b0160bba2d0d2,
    0x6770003b3001728003d1800180000395000a320003400029380029400015a001c300065680063d0007f0000bc00016d8001b8000004000618003890002b4000842000a880016d800183⟩)]

def sum1 : Subtotal samples :=
  subtotal (check NestPlan.price samples Panel.nest records1)
    (eval% Pages.write (batch NestPlan.price samples records1)) (by decide +kernel)

def total : Subtotal samples :=
  (sum0.add sum1)

end Blocks
end Shannon.Flower.Wide.Certificate
