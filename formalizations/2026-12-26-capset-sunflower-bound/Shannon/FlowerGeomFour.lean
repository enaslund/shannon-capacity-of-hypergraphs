module

public import Shannon.FlowerGeomBlocks
public import Shannon.FlowerGeomTags

@[expose] public section

/-!
# Keeping the full mask in the four-position graph

The cycle edges 12, 48, 36, 24 carry the same extra positions.
The other two edges, 20 and 40, occur alongside the full mask 60.
Two quotient trees use 25 and 42 masks respectively.
-/

noncomputable section
namespace Shannon.Flower.Mask
open Tensor Target
open Shannon.Flower.Mask.Tree (ord add one)
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

private def extra (x : ℕ) := ord (ord (one (x+192)) (one (x+64))) (one (x+128))

private def two :=
  let high := add (add (extra 12) (extra 48)) (add (extra 36) (extra 24))
  let low := ord (ord (.row [212,232]) (.row [84,168,60])) (add (one 104) (ord (one 148) (one 20)))
  ord (ord (ord high low) (.row [12,36])) (ord (.row [40,48]) (one 24))

private def both (x : ℕ) := ord (one (x+256)) (one x)

private def repeated (x : ℕ) := ord (extra (x+256)) (extra x)

private def three :=
  let high := add (add (repeated 12) (repeated 48)) (add (repeated 36) (repeated 24))
  let i := add (both 212) (one 488)
  let j := add (add (both 148) (both 60)) (one 360)
  let k := add (both 84) (ord (one 424) (one 296))
  let l := add (both 20) (extra 40)
  ord high (ord (ord (ord (ord i j) k) l) (one 40))

variable {T : Graph} (V : Global T) {t w v : ℝ}

private lemma value_two : two.eval V (tagged t w 1) = W2 V t w := by
  simp only [two,extra,one,Tree.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simp +decide only [tagged, ↓reduceIte, mul_one, one_mul]
  change S V (S V (S V (tagPair V t w + tagPair V t w + (tagPair V t w + tagPair V t w))
    (S V (S V (t*w + t*w) (t+(w+1))) (t + S V w 1))) (1+1)) (S V (1+1) 1) = _
  unfold W2
  ring_nf

private lemma value_three (ht : 0 < t) (hw : 0 < w) (hv : 0 < v) :
    three.eval V (tagged t w v) = W3 V t w v := by
  have full {a : ℝ} (ha : 0 ≤ a) : S V (a*v) a = a*S V v 1 := by
    simpa only [mul_one] using S_mul V ha v 1
  have extraV : S V (S V (t*w*v) (t*v)) (w*v) = v*tagPair V t w := by
    unfold tagPair
    rw [← S_mul V hv.le,← S_mul V hv.le]
    ring_nf
  have cycle : S V (v*tagPair V t w) (tagPair V t w) = tagPair V t w*S V v 1 := by
    rw [mul_comm,full (show 0 ≤ tagPair V t w from ordered.nonneg V _)]
  have low : S V (w*v) v = v*S V w 1 := by
    rw [← S_mul V hv.le,mul_one,mul_comm]
  simp only [three,repeated,both,extra,one,Tree.eval,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  simp +decide only [tagged, ↓reduceIte, mul_one, one_mul]
  simp only [extraV,← tagPair.eq_def,cycle,full (mul_pos ht hw).le,full hw.le,full ht.le,low]
  unfold W3
  ring_nf

private lemma price_two (ht : 0 < t) (hw : 0 < w) :
    W2 V t w ≤ W V * (S V t 1 * S V w 1) := by
  have h := two.sound V (pos_tagged ht hw one_pos) (by decide +kernel)
  rw [value_two] at h
  have e := h.product (b := four) (by decide) 6 8 (tags t w 1)
    (pos_tags ht hw one_pos) (by decide +kernel) (by
      intro x _
      rw [digit_succ (n := 7) (by decide),digit_succ (n := 6) (by decide)]
      simp [tagged,tags,digits])
  rw [cost_succ V (n := 7) (by decide),cost_succ V (n := 6) (by decide),
    show cost V (tags t w 1) 6 6 = 1 from by simp [cost],one_mul] at e
  exact e

private lemma price_three (ht : 0 < t) (hw : 0 < w) (hv : 0 < v) :
    W3 V t w v ≤ W V * (S V t 1 * S V w 1 * S V v 1) := by
  have h := three.sound V (pos_tagged ht hw hv) (by decide +kernel)
  rw [value_three V ht hw hv] at h
  have e := h.product (b := four) (by decide) 6 9 (tags t w v)
    (pos_tags ht hw hv) (by decide +kernel) (by
      intro x _
      rw [digit_succ (n := 8) (by decide),digit_succ (n := 7) (by decide),
        digit_succ (n := 6) (by decide)]
      simp [tagged,tags,digits])
  rw [cost_succ V (n := 8) (by decide),cost_succ V (n := 7) (by decide),
    cost_succ V (n := 6) (by decide),
    show cost V (tags t w v) 6 6 = 1 from by simp [cost],one_mul] at e
  exact e

private lemma price_le {x : ℝ} (hx : x ≤ W V) : S V (G V) x ≤ B V := by
  refine le_trans (ordered.mono V (u := ![G V,W V]) ?_ ?_) (p_five V)
  · intro i
    fin_cases i
    · exact ordered.nonneg V _
    · exact (V.pos _).le
  · intro i
    fin_cases i
    · exact le_rfl
    · exact hx

private lemma pos (a : ℝ) : 0 < S V a 1 := one_pos.trans_le (ordered.lower V ![a,1] 1)

lemma b_two (ht : 0 < t) (hw : 0 < w) :
    S V (G V) (W2 V t w / (S V t 1 * S V w 1)) ≤ B V :=
  price_le V ((div_le_iff₀ (mul_pos (pos V _) (pos V _))).mpr (price_two V ht hw))

lemma b_three (ht : 0 < t) (hw : 0 < w) (hv : 0 < v) :
    S V (G V) (W3 V t w v / (S V t 1 * S V w 1 * S V v 1)) ≤ B V :=
  price_le V ((div_le_iff₀ (mul_pos (mul_pos (pos V _) (pos V _)) (pos V _))).mpr
    (price_three V ht hw hv))

end Shannon.Flower.Mask
