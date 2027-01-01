module

public import Shannon.SunContacts
import Mathlib.Tactic.Eval
meta import Shannon.SunContacts

@[expose] public section

namespace Shannon.Flower.Wide.Certificate
open Product Shannon.Flower.Stream

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-! # Bounds at individual contacts -/

namespace Direct

def records0 : List (ℕ × Basic) := [
  (3928613940876674, .unit 1534),
  (5937650433814652, .unit 1808),
  (1660649849451050, .unit 1892),
  (1757602660766105, .unit 1891),
  (2698692709017382, .unit 1809),
  (2156194259954407, .unit 1893),
  (2173034676181958, .unit 1716),
  (280103781058100, .unit 1535),
  (9772864619085798, .unit 1471),
  (17419630506688454, .unit 1774),
  (68961482814529032, .unit 1578),
  (70264960312546376, .unit 551),
  (7957731610757173, .unit 1072),
  (27938209474492504, .unit 1890),
  (101526221279641840, .unit 1533),
  (5497290016097403, .unit 681),
  (3689598728892525, .unit 1577),
  (2966190905156352, .unit 974),
  (2152995288, .unit 1676),
  (1931084316398420, .unit 1448),
  (1798546741326614, .unit 1159),
  (1293430881123416, .unit 1807),
  (1137805990193802, .unit 1532),
  (14292987908, .unit 1889),
  (14204677992, .unit 1596),
  (18320362075, .unit 1697),
  (259551784956563, .unit 1541),
  (8765071900774067, .odd 3396),
  (2207364346094001, .odd 3572),
  (17084969146, .unit 1393),
  (213527335916220, .odd 2818),
  (5705200418351246, .complete 1427),
  (62881226934392, .bound .corner 167 0 false),
  (70556616292669, .bound .corner 167 1 false),
  (1979141985305328, .bound .bin 31 1 false),
  (79228303986969760, .bound .bin 0 0 true),
  (165733241341186, .odd 3222),
  (404972237455856, .odd 3224),
  (85178021674148, .odd 2858),
  (53727335777908, .odd 1968),
  (28194488286349388, .odd 1438),
  (357521745650960, .odd 2580),
  (109456250048539, .odd 2860),
  (68340735424098, .odd 2862),
  (360309802366276, .odd 2108),
  (222831717431557, .odd 3042),
  (2043155728669499, .odd 3574),
  (987467083981813, .odd 3398),
  (602904406266850, .odd 2642),
  (25587791335258008, .odd 2098),
  (19224560105187, .odd 2928),
  (109272026043648, .bound .bin 1400 1 false),
  (83128190912299, .bound .bin 65 1 false),
  (94799427797407, .bound .bin 1510 1 false),
  (80472275504992, .bound .bin 1263 1 false),
  (69253168806703, .bound .bin 778 1 false),
  (51035845770135, .bound .bin 765 1 false),
  (47609474748097, .bound .bin 867 1 false),
  (45227696987611, .bound .bin 426 1 false),
  (42192368181216, .bound .bin 382 1 false),
  (40487746203001, .bound .bin 875 1 false),
  (26873045493513, .bound .bin 291 1 false),
  (25871259499875, .bound .bin 383 1 false),
  (25110455756916, .bound .bin 639 1 false),
  (24362969027841, .bound .bin 746 1 false),
  (23652644913882, .bound .bin 1072 1 false),
  (22865328844191, .bound .bin 1129 1 false),
  (22023497364720, .bound .bin 108 1 false),
  (21628072839622, .bound .bin 1453 1 false),
  (21159905850573, .bound .bin 1130 1 false),
  (20639892077527, .bound .bin 311 1 false),
  (19604368948515, .bound .bin 716 1 false),
  (18690462684365, .bound .bin 1018 1 false),
  (18082419042057, .bound .bin 1574 1 false),
  (17535265442271, .bound .bin 843 1 false),
  (15012422666511, .bound .bin 1178 1 false),
  (14655857402244, .bound .bin 717 1 false),
  (14299786661104, .bound .bin 699 1 false),
  (13956185695039, .bound .bin 1127 1 false),
  (13739028197403, .bound .bin 87 1 false),
  (13187315989678, .bound .bin 779 1 false),
  (12792518862537, .bound .bin 841 1 false),
  (10357893233399, .bound .bin 839 1 false),
  (10218779475868, .bound .bin 20 1 false),
  (10023172579713, .bound .bin 1291 1 false),
  (16400829857050, .bound .bin 928 1 false),
  (15950479041742, .bound .bin 978 1 false),
  (15555857167074, .bound .bin 1172 1 false),
  (14362148894500, .bound .bin 1179 1 false),
  (13819152853477, .bound .bin 1258 1 false),
  (13453767643895, .bound .bin 1307 1 false),
  (13169077917084, .bound .bin 873 1 false),
  (12828220608870, .bound .bin 598 1 false),
  (12010098533052, .bound .bin 555 1 false),
  (9930534529704, .bound .bin 1445 1 false),
  (402266540165520, .bound .bin 1432 1 false),
  (28221864562954, .bound .bin 745 1 false),
  (17818838402008, .bound .bin 1118 1 false),
  (46647246647800, .bound .bin 1259 1 false),
  (22510131187120, .bound .bin 1013 1 false),
  (14883558397446, .bound .bin 1337 1 false),
  (11531149899125, .bound .bin 1673 1 false),
  (9996607648826, .bound .bin 1528 1 false),
  (5838194865488, .bound .bin 1113 1 false),
  (5509210219769, .bound .bin 1173 1 false),
  (4904005949226, .bound .bin 1206 1 false),
  (15565621105346, .bound .bin 62 1 false),
  (14443909312863, .bound .bin 1036 1 false),
  (13603301063365, .bound .bin 542 1 false),
  (12623830469523, .bound .bin 740 1 false),
  (11379351441242, .bound .bin 955 1 false),
  (58047409433305352, .bound .bin 1915 0 true)]

def sum0 : Subtotal samples :=
  subtotal (check Basic.price samples Panel.basic records0)
    (eval% Pages.write (batch Basic.price samples records0)) (by decide +kernel)

def total : Subtotal samples :=
  sum0

end Direct
end Shannon.Flower.Wide.Certificate
