module

public import Shannon.FlowerGeomBlocks
public import Shannon.FlowerGeomTags

@[expose] public section

/-!
# Arranging the two positive arms

X and Y use one new position. It is bit 6 in the seven-site layout and
either bit 6 or bit 7 in the crossed layout. The second version of Y
replaces its lower branch by a six-site shell missing one singleton.
-/

noncomputable section
namespace Shannon.Flower.Mask
open Tensor Target Schedule
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def shift (c : ℕ) (l : List ℕ) := l.map (· ||| c)

def xs := shift 64 odd ++ (even ++ [64])
def xs₀ := shift 128 odd ++ even

def top (d : ℕ) := shift (d ||| 1) fiveOdd.masks ++ shift 1 five
def bottom (d : ℕ) := shift d five ++ fiveOdd.masks
def ys (d : ℕ) := top d ++ ([1] ++ bottom d)

variable {T : Graph} {V : Global T} {t w a r : ℝ} {l : List ℕ}

private lemma fixed_aux (c : ℕ) {x : ℕ} (hx : x < 64) :
    tagged t w 1 (x ||| c) = tagged t w 1 c := by
  have h6 : x.testBit 6 = false := Nat.testBit_lt_two_pow hx
  have h7 : x.testBit 7 = false := Nat.testBit_lt_two_pow (by omega)
  simp [tagged,Nat.testBit_or,h6,h7]

private lemma fixed (h : Pay V unit l a) (c m : ℕ) (hr : 0 < r)
    (hc : tagged t w 1 c = r) (hm : ∀ x ∈ l, x < 64 ∧ (x ||| c) &&& m = x) :
    Pay V (tagged t w 1) (shift c l) (r*a) := by
  apply h.lift m c hr (fun x hx => (hm x hx).2)
  intro x hx
  rw [fixed_aux c (hm x hx).1,hc,unit,mul_one]

private lemma plain (h : Pay V unit l a) (hm : ∀ x ∈ l, x < 64) :
    Pay V (tagged t w 1) l a := by
  apply Region.Has.embed (E := host (tagged t w 1)) h id (fun _ hx => hx) (fun _ _ _ _ _ _ => id)
  intro x hx
  change tagged t w 1 x = 1
  simpa [tagged] using fixed_aux (t := t) (w := w) 0 (hm x hx)

lemma tag_point (V : Global T) {c : ℕ} (hr : 0 < r) (hc : tagged t w 1 c = r) :
    Pay V (tagged t w 1) [c] r := Region.point (by simp) hr hc

variable (V)

lemma price_xs (ht : 0 < t) : Pay V (tagged t w 1) xs (X V (P V) (Q V) t) := by
  have h := fixed (t := t) (w := w) (whole V (b := odd) (by decide)) 64 63 ht
    (by simp +decide [tagged]) (by decide +kernel)
  have q := plain (t := t) (w := w) (whole V (b := even) (by decide)) (by decide +kernel)
  have z := tag_point V (t := t) (w := w) (c := 64) ht (by simp +decide [tagged])
  exact h.ord (q.sum z (by decide +kernel)) (avoid_bit 6 (by decide +kernel))

lemma price_xs₀ (hw : 0 < w) : Pay V (tagged t w 1) xs₀ (S V (w*P V) (Q V)) := by
  have h := fixed (t := t) (w := w) (whole V (b := odd) (by decide)) 128 63 hw
    (by simp +decide [tagged]) (by decide +kernel)
  exact h.ord (plain (whole V (b := even) (by decide)) (by decide +kernel))
    (avoid_bit 7 (by decide +kernel))

private lemma price_top (d : ℕ) (hd : d = 64 ∨ d = 128) (hr : 0 < r)
    (he : tagged t w 1 d = r) :
    Pay V (tagged t w 1) (top d) (S V (r*(5*A V 1 1 1)) (B V)) := by
  have h := fixed (t := t) (w := w) (five_odd V) (d ||| 1) 62 hr
    (by rw [Nat.or_comm,fixed_aux _ (by decide : 1 < 64),he])
    (by rcases hd with rfl|rfl <;> decide +kernel)
  have k := fixed (t := t) (w := w) (whole V (b := five) (by decide)) 1 62 one_pos
    (by simp +decide [tagged]) (by decide +kernel)
  rw [one_mul] at k
  exact h.ord k (by rcases hd with rfl|rfl <;> decide +kernel)

lemma price_ys (d : ℕ) (hd : d = 64 ∨ d = 128) (hr : 0 < r) (he : tagged t w 1 d = r) :
    Pay V (tagged t w 1) (ys d) (Y V (B V) r) := by
  have k := fixed (whole V (b := five) (by decide)) d 62 hr he
    (by rcases hd with rfl|rfl <;> decide +kernel)
  have b := k.ord (plain (five_odd V) (by decide +kernel))
    (by rcases hd with rfl|rfl <;> decide +kernel)
  have z := tag_point V (t := t) (w := w) (c := 1) one_pos (by simp +decide [tagged])
  have c := z.sum b (by rcases hd with rfl|rfl <;> decide +kernel)
  exact (price_top V d hd hr he).ord c (avoid_bit 0 (by rcases hd with rfl|rfl <;> decide +kernel))


def plain5 : List ℕ := [2,4,8,16,32]
def left5 : List ℕ := [70,74,84,26,28,38,104,44,112,50]
def right5 : List ℕ := [56,52,42,100,98,88,22,82,14,76]

def reduced := plain5 ++ [126] ++ left5 ++ right5
def crane := top 64 ++ ([1] ++ reduced)

private lemma price_reduced (ht : 0 < t) (hw : 0 < w) :
    Pay V (tagged t w 1) reduced (shellCost V 5 t (5*(1+t))) := by
  have h := pos_tagged ht hw one_pos
  have a := row V h (l := plain5) (by decide +kernel)
  have b := tag_point V (t := t) (w := w) (c := 126) ht (by simp +decide [tagged])
  have c := row V h (l := left5) (by decide +kernel)
  have d := row V h (l := right5) (by decide +kernel)
  have he := a.shell b c d (by decide +kernel)
  have ea : (plain5.map (tagged t w 1)).sum = 5 := by
    simp +decide [plain5,tagged]
    norm_num
  have ec : (left5.map (tagged t w 1)).sum = 5*(1+t) := by
    simp +decide [left5,tagged]
    ring
  have ed : (right5.map (tagged t w 1)).sum = 5*(1+t) := by
    simp +decide [right5,tagged]
    ring
  rw [ea,ec,ed] at he
  exact he

lemma price_crane (ht : 0 < t) (hw : 0 < w) :
    Pay V (tagged t w 1) crane (Yminus V (B V) t) := by
  have z := tag_point V (t := t) (w := w) (c := 1) one_pos (by simp +decide [tagged])
  have c := z.sum (price_reduced V ht hw) (by decide +kernel)
  have h := price_top V (t := t) (w := w) 64 (.inl rfl) ht (by simp +decide [tagged])
  exact h.ord c (avoid_bit 0 (by decide +kernel))

end Shannon.Flower.Mask
