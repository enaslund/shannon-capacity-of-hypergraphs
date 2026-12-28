module

public import Shannon.FlowerGeomPairs

@[expose] public section

/-!
# The 42- and 50-cell estimates on the four-position even block

Edges 20 and 40 are the low matching. The larger layout defers both
of its untagged entries. These are attached to cycle edges 48 and 36
respectively, in the two middle steps of the final ordered chain.
-/

noncomputable section
namespace Shannon.Flower.Mask.Pairs
open Tensor Target
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

variable {T : Graph} {V : Global T} {t w u z r : ℝ}

private lemma full (t w : ℝ) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) (x : ℕ) (hx : x ∈ [12,20,24,36,48,60]) :
    Pay V (lanes t w u z) (both x) 1 := by
  apply together hu hz hs one_pos
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [lanes,tagged]

private lemma matching (ht : 0 < t) (hw : 0 < w) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) : Pay V (lanes t w u z) bottom (Wide.bridge V t w u) := by
  have i := together (t := t) (w := w) (x := 212) hu hz hs (mul_pos ht hw)
    (by simp +decide [lanes,tagged]) (by simp +decide [lanes,tagged])
  have j := together (t := t) (w := w) (x := 148) hu hz hs hw
    (by simp +decide [lanes,tagged]) (by simp +decide [lanes,tagged])
  have k := together (t := t) (w := w) (x := 84) hu hz hs ht
    (by simp +decide [lanes,tagged]) (by simp +decide [lanes,tagged])
  have x := i.sum (point V (x := 488) (mul_pos (mul_pos ht hw) hu)
    (by simp +decide [lanes,tagged])) (by decide +kernel)
  have y := (j.sum (full t w hu hz hs 60 (by decide)) (by decide +kernel)).sum
    (point V (x := 360) (mul_pos ht hu) (by simp +decide [lanes,tagged])) (by decide +kernel)
  have z' := k.sum ((point V (x := 424) (mul_pos hw hu)
    (by simp +decide [lanes,tagged])).ord
    (point V (x := 296) hu (by simp +decide [lanes,tagged])) (by decide)) (by decide +kernel)
  have p := (x.ord y (by decide +kernel)).ord z' (by decide +kernel)
  have e : S V (w*u) u = u*S V w 1 := by rw [← S_mul V hu.le,mul_one,mul_comm]
  rw [e,show t*w+t*w*u = t*w*(1+u) by ring] at p
  exact p

private lemma low (hz : 0 < z) (u : ℝ) (h : Pay V (tagged t w 1) beam r) :
    Pay V (lanes t w u z) (level 40) (z*r) := by
  apply lift _ h hz (by decide)
  simp only [beam,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl) <;> simp +decide [lanes,tagged] <;> ring

theorem narrow (ht : 0 < t) (hw : 0 < w) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) : Wide.thin V t w u z ≤ W V * S V t 1 * S V w 1 := by
  have h := Corner.beam_plain V ht hw
  have x := (full t w hu hz hs 20 (by decide)).sum (low hz u h) (by decide +kernel)
  have p := (matching ht hw hu hz hs).ord x (by decide +kernel)
  have q := p.ord (point V (x := 40) hz (by simp +decide [lanes,tagged])) (by decide +kernel)
  have r := (cycle hu hz hs h).ord q (by decide +kernel)
  exact budget ht hw hu hz hs r (by decide +kernel)

theorem wide {a b c d : ℝ} (ht : 0 < t) (hw : 0 < w) (hu : 0 < u) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : S V u z = 1) (hK : Adm.K V a b c d = 1) :
    Wide.late V t w u z a b c d ≤ W V * S V t 1 * S V w 1 := by
  have h := Corner.beam_tagged V ht hw ha hb hc hd hK
  have x := (point V (x := 276) hu (by simp +decide [lanes,tagged])).sum
    (low hz u h) (by decide +kernel)
  have p := (matching ht hw hu hz hs).ord x (by decide +kernel)
  have q := (cycle hu hz hs h).ord p (by decide +kernel)
  have s := (full t w hu hz hs 48 (by decide)).sum
    (point V (x := 20) hz (by simp +decide [lanes,tagged])) (by decide +kernel)
  have r := (full t w hu hz hs 36 (by decide)).sum
    (point V (x := 40) hz (by simp +decide [lanes,tagged])) (by decide +kernel)
  have v := q.ord (full t w hu hz hs 24 (by decide)) (by decide +kernel)
  have g := (v.ord s (by decide +kernel)).ord r (by decide +kernel)
  have e := g.ord (full t w hu hz hs 12 (by decide)) (by decide +kernel)
  exact budget ht hw hu hz hs e (by decide +kernel)

end Shannon.Flower.Mask.Pairs
