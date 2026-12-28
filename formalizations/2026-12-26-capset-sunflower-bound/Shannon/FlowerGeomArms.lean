module

public import Shannon.FlowerGeomBlocks
public import Shannon.FlowerGeomTags

@[expose] public section

/-!
# Arranging the two positive arms

X and Y use one new position. It is bit 6 in the seven-site layout and
either bit 6 or bit 7 in the crossed layout. At each ordered split
of Y we move down a singleton on an ordinary site. On three ordinary
sites the upper branch is a ternary line.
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
def third (d : ℕ) := [24 ||| d,40 ||| d,56]
def y₃ (d : ℕ) := third d ++ ([8] ++ ([48 ||| d] ++ [16,32]))

def fourth (d : ℕ) :=
  Tree.ord (.ord (.one (60 ||| d)) (.row [12 ||| d,20 ||| d,36 ||| d]))
    (.ord (.row [28,44]) (.one 52))

def y₄ (d : ℕ) := (fourth d).masks ++ ([4] ++ y₃ d)
def y₅ (d : ℕ) := (shift d side ++ shift 2 four) ++ ([2] ++ y₄ d)
def ys (d : ℕ) := top d ++ ([1] ++ y₅ d)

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

lemma price_xs (ht : 0 < t) : Pay V (tagged t w 1) xs (Wide.high V (P V) (Q V) t) := by
  have h := fixed (t := t) (w := w) (whole V (b := odd) (by decide)) 64 63 ht
    (by simp +decide [tagged]) (by decide +kernel)
  have q := plain (t := t) (w := w) (whole V (b := even) (by decide)) (by decide +kernel)
  have z := tag_point V (t := t) (w := w) (c := 64) ht (by simp +decide [tagged])
  unfold Wide.high
  rw [add_comm t]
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

private lemma price_y₃ (d : ℕ) (hd : d = 64 ∨ d = 128) (hr : 0 < r)
    (he : tagged t w 1 d = r) :
    Pay V (tagged t w 1) (y₃ d) (S V (K V r r 1) (1+S V r 2)) := by
  have h (x : ℕ) (hx : x < 64) := (fixed_aux (t := t) (w := w) d hx).trans he
  have k : Pay V (tagged t w 1) (third d) (K V r r 1) := by
    refine node ternary ![[24 ||| d],[40 ||| d],[56]] ![r,r,1] ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact tag_point V hr (h _ (by decide))
      · exact tag_point V hr (h _ (by decide))
      · exact tag_point V one_pos (by simp +decide [tagged])
    · rcases hd with rfl|rfl <;> decide
    · unfold ternary C3
      rcases hd with rfl|rfl <;> decide +kernel
  have p := plain (t := t) (w := w) (row V (w := unit) (fun _ => one_pos)
    (l := [16,32]) (by decide +kernel)) (by decide)
  norm_num [unit] at p
  have a := (tag_point V hr (h 48 (by decide))).ord p
    (by rcases hd with rfl|rfl <;> decide +kernel)
  have b := (tag_point V (c := 8) one_pos (by simp +decide [tagged])).sum a
    (by rcases hd with rfl|rfl <;> decide +kernel)
  exact k.ord b (by rcases hd with rfl|rfl <;> decide +kernel)

private lemma price_y₄ (d : ℕ) (hd : d = 64 ∨ d = 128) (hr : 0 < r)
    (he : tagged t w 1 d = r) (ht : 0 < t) (hw : 0 < w) :
    Pay V (tagged t w 1) (y₄ d)
      (S V (S V (r*S V 1 3) (S V 2 1)) (1+S V (K V r r 1) (1+S V r 2))) := by
  have h := (fourth d).sound V (pos_tagged ht hw one_pos)
    (by rcases hd with rfl|rfl <;> decide +kernel)
  have e : (fourth d).eval V (tagged t w 1) = S V (r*S V 1 3) (S V 2 1) := by
    rw [← S_mul V hr.le,← he]
    rcases hd with rfl|rfl <;> simp +decide [fourth,Tree.eval,Tree.one,tagged] <;> ring_nf
  rw [e] at h
  have b := (tag_point V (c := 4) one_pos (by simp +decide [tagged])).sum
    (price_y₃ V d hd hr he) (by rcases hd with rfl|rfl <;> decide +kernel)
  exact h.ord b (by rcases hd with rfl|rfl <;> decide +kernel)

lemma price_ys (d : ℕ) (hd : d = 64 ∨ d = 128) (hr : 0 < r)
    (he : tagged t w 1 d = r) (ht : 0 < t) (hw : 0 < w) :
    Pay V (tagged t w 1) (ys d) (Wide.low V (B V) (W V) (G V) r) := by
  have g := fixed (whole V (b := side) (by decide)) d 63 hr he
    (by rcases hd with rfl|rfl <;> decide +kernel)
  have u := fixed (t := t) (w := w) (whole V (b := four) (by decide)) 2 60 one_pos
    (by simp +decide [tagged]) (by decide +kernel)
  rw [one_mul] at u
  have h := g.ord u (by rcases hd with rfl|rfl <;> decide +kernel)
  have e := (tag_point V (c := 2) one_pos (by simp +decide [tagged])).sum
    (price_y₄ V d hd hr he ht hw) (by rcases hd with rfl|rfl <;> decide +kernel)
  have p := h.ord e (by rcases hd with rfl|rfl <;> decide +kernel)
  have a := (tag_point V (c := 1) one_pos (by simp +decide [tagged])).sum p
    (by rcases hd with rfl|rfl <;> decide +kernel)
  unfold Wide.low
  rw [show 5*(r*A V 1 1 1) = r*(5*A V 1 1 1) by ring]
  exact (price_top V d hd hr he).ord a (avoid_bit 0 (by rcases hd with rfl|rfl <;> decide +kernel))

end Shannon.Flower.Mask
