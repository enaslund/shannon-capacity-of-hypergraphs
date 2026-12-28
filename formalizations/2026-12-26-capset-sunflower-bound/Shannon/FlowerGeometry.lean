module

public import Shannon.FlowerGeomFour
public import Shannon.FlowerGeomArms

@[expose] public section

/-!
# Seven-site and crossed eight-site products

For the crossed layout the first positive arm prefixes bit 7 to X.
The second prefixes bit 6 to Y with the other order of the two bits.
The singleton at bit 7 occurs only on the first side. Both layouts
allow the lower branch with a missing singleton.
-/

noncomputable section
namespace Shannon.Flower
open Tensor Target Mask
set_option maxRecDepth 5000
set_option maxHeartbeats 12000000

variable {T : Graph} {V : Global T} {t w a : ℝ} {l : List ℕ}

private lemma seven (ht : 0 < t) (hl : l = ys 64 ∨ l = crane) (h : Pay V (tagged t 1 1) l a) :
    A V 1 (X V (P V) (Q V) t) a ≤ S V 1 1 ^ 6 * S V t 1 := by
  have z := tag_point V (t := t) (w := 1) (c := 0) one_pos (by simp [tagged])
  have e := z.signed (price_xs V ht) h (empty_center (by rcases hl with rfl|rfl <;> decide +kernel))
  exact e.seven ht (by rcases hl with rfl|rfl <;> decide +kernel)

private lemma add_seventh (hw : 0 < w) (h : Pay V (tagged t w 1) xs a) :
    Pay V (tagged t w 1) (shift 128 xs) (w*a) := by
  apply h.lift 127 128 hw (by decide +kernel)
  intro x hx
  have e : x.testBit 7 = false := (show ∀ x ∈ xs, x.testBit 7 = false by decide +kernel) x hx
  simp +decide [tagged,Nat.testBit_or,e,mul_comm t w]

private lemma add_sixth (ht : 0 < t) (h : Pay V (tagged t w 1) (ys 128) a) :
    Pay V (tagged t w 1) (shift 64 (ys 128)) (t*a) := by
  apply h.lift 191 64 ht (by decide +kernel)
  intro x hx
  have e : x.testBit 6 = false := (show ∀ x ∈ ys 128, x.testBit 6 = false by decide +kernel) x hx
  simp +decide [tagged,Nat.testBit_or,e]

private def right := shift 64 (ys 128) ++ (xs₀ ++ [64])

private lemma other (V : Global T) (ht : 0 < t) (hw : 0 < w) :
    Pay V (tagged t w 1) right (S V (t*Y V (B V) w) (S V (w*P V) (Q V)+t)) := by
  have e := price_ys V (t := t) (w := w) 128 (.inr rfl) hw (by simp +decide [tagged])
  have z := tag_point V (t := t) (w := w) (c := 64) ht (by simp +decide [tagged])
  have q := (price_xs₀ V hw).sum z (by decide +kernel)
  exact (add_sixth ht e).ord q (avoid_bit 6 (by decide +kernel))

private lemma eight (ht : 0 < t) (hw : 0 < w) (hl : l = ys 64 ∨ l = crane)
    (h : Pay V (tagged t w 1) l a) :
    A V 1 (S V (w * X V (P V) (Q V) t) (a + w))
      (S V (t * Y V (B V) w) (S V (w * P V) (Q V) + t)) ≤ S V 1 1 ^ 6 * S V t 1 * S V w 1 := by
  have z := tag_point V (t := t) (w := w) (c := 0) one_pos (by simp [tagged])
  have r := tag_point V (t := t) (w := w) (c := 128) hw (by simp +decide [tagged])
  have y := h.sum r (by rcases hl with rfl|rfl <;> decide +kernel)
  have x := add_seventh hw (price_xs V (w := w) ht)
  have k := x.ord y (avoid_bit 7 (by rcases hl with rfl|rfl <;> decide +kernel))
  have e := z.signed k (other V ht hw) (empty_center (by rcases hl with rfl|rfl <;> decide +kernel))
  exact e.eight ht hw (by rcases hl with rfl|rfl <;> decide +kernel)

theorem geometry (V : Global T) : Nonempty (Geometry V) := by
  have hp := bounds V (b := odd) (by decide)
  have hq := bounds V (b := even) (by decide)
  have hb := bounds V (b := five) (by decide)
  refine ⟨⟨P V,Q V,B V,hp.1,hq.1,hb.1,hp.2.trans ?_,hq.2.trans ?_,hb.2.trans ?_,
    p_odd V,p_even V,fun _ _ => b_two V,fun _ _ _ => b_three V,p_prime V,?_,?_,?_,?_⟩⟩
  · rw [show odd.length = 27 by decide]; norm_num
  · rw [show even.length = 30 by decide]; norm_num
  · rw [show five.length = 15 by decide]; norm_num
  · intro t ht
    exact seven ht (.inl rfl) (price_ys V 64 (.inl rfl) ht (by simp +decide [tagged]))
  · intro t w ht hw
    exact eight ht hw (.inl rfl) (price_ys V 64 (.inl rfl) ht (by simp +decide [tagged]))
  · intro t ht
    exact seven ht (.inr rfl) (price_crane V ht one_pos)
  · intro t w ht hw
    exact eight ht hw (.inr rfl) (price_crane V ht hw)

end Shannon.Flower
