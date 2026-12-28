module

public import Shannon.FlowerGeomBlocks
public import Shannon.FlowerGeomCorner

@[expose] public section

/-!
# The common part of two three-tag comparisons

The third tag already has price one and weights `(u,z)`. The other
tags have weights `(t,1)` and `(w,1)`. All four cycle edges receive
copies of the same estimate for the three nonempty tag masks.
-/

noncomputable section
namespace Shannon.Flower.Mask.Pairs
open Tensor Target
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def lanes (t w u z : ℝ) (x : ℕ) := tagged t w 1 x * if x.testBit 8 then u else z

def both (x : ℕ) := [x+256,x]
def level (x : ℕ) := beam.map (· ||| x)
def copies (x : ℕ) := level (x+256) ++ level x

def high := copies 12 ++ copies 48 ++ copies 36 ++ copies 24
def bottom := (both 212 ++ [488]) ++ (both 148 ++ both 60 ++ [360]) ++ (both 84 ++ [424,296])

variable {T : Graph} {V : Global T} {t w u z r a : ℝ} {l : List ℕ}

lemma budget (ht : 0 < t) (hw : 0 < w) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) (h : Pay V (lanes t w u z) l a)
    (hl : ∀ x ∈ l, x < 2^9 ∧ x % 2^6 ∈ four) :
    a ≤ W V * S V t 1 * S V w 1 := by
  have e : Pay V (tagged t w (u/z)) l (z⁻¹*a) := by
    refine Region.Has.scaled h (inv_pos.mpr hz) id (fun _ e => e)
      (fun _ _ _ _ _ _ => id) ?_
    intro x _
    change tagged t w (u/z) x = z⁻¹ * lanes t w u z x
    unfold lanes tagged
    split_ifs <;> field_simp
  have p := e.product (b := four) (by decide) 6 9 (tags t w (u/z))
    (pos_tags ht hw (div_pos hu hz)) hl (by
      intro x _
      rw [digit_succ (n := 8) (by decide),digit_succ (n := 7) (by decide),
        digit_succ (n := 6) (by decide)]
      simp [tagged,tags,digits])
  have eq : S V (u/z) 1 = z⁻¹ :=
    eq_inv_of_mul_eq_one_right ((S_scale V u z hu.le hz).symm.trans hs)
  rw [cost_succ V (n := 8) (by decide),cost_succ V (n := 7) (by decide),
    cost_succ V (n := 6) (by decide),show cost V (tags t w (u/z)) 6 6 = 1 from by simp [cost],
    one_mul,show tags t w (u/z) 6 = t from rfl,show tags t w (u/z) 7 = w from rfl,
    show tags t w (u/z) 8 = u/z from rfl,eq] at p
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hz)).mp
    (p.trans_eq (by unfold W; ring))

lemma point (V : Global T) {x : ℕ} (ha : 0 < a) (he : lanes t w u z x = a) :
    Pay V (lanes t w u z) [x] a := Region.point (x := x) (by simp) ha he

lemma together {x : ℕ} (hu : 0 < u) (hz : 0 < z) (hs : S V u z = 1)
    (ha : 0 < a) (he : lanes t w u z (x+256) = a*u)
    (hf : lanes t w u z x = a*z) : Pay V (lanes t w u z) (both x) a := by
  have e : Avoid [x+256] [x] := by
    simp only [Avoid,List.mem_singleton,forall_eq]
    intro h
    have hx : x+256 ≤ x := by simpa using (Nat.left_le_or.trans_eq h.1)
    omega
  have q := (point V (mul_pos ha hu) he).ord (point V (mul_pos ha hz) hf) e
  rw [S_mul V ha.le,hs,mul_one] at q
  exact q

lemma lift (x : ℕ) (h : Pay V (tagged t w 1) beam r) (ha : 0 < a)
    (e : ∀ y ∈ beam, (y ||| x) &&& 192 = y)
    (f : ∀ y ∈ beam, lanes t w u z (y ||| x) = a*tagged t w 1 y) :
    Pay V (lanes t w u z) (level x) (a*r) := h.lift 192 x ha e f

private lemma copy (x : ℕ) (hx : x ∈ [12,48,36,24]) (hu : 0 < u) (hz : 0 < z)
    (hs : S V u z = 1) (h : Pay V (tagged t w 1) beam r) :
    Pay V (lanes t w u z) (copies x) r := by
  have g : Pay V (lanes t w u z) (level (x+256)) (u*r) := by
    apply lift _ h hu
    · exact (by decide : ∀ x ∈ [12,48,36,24], ∀ y ∈ beam, (y ||| (x+256)) &&& 192 = y) x hx
    · simp only [beam,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl <;> rintro _ (rfl|rfl|rfl) <;>
        simp +decide [lanes,tagged] <;> ring
  have j : Pay V (lanes t w u z) (level x) (z*r) := by
    apply lift _ h hz
    · exact (by decide : ∀ x ∈ [12,48,36,24], ∀ y ∈ beam, (y ||| x) &&& 192 = y) x hx
    · simp only [beam,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl <;> rintro _ (rfl|rfl|rfl) <;>
        simp +decide [lanes,tagged] <;> ring
  have e : Avoid (level (x+256)) (level x) := by
    exact (by decide +kernel : ∀ y ∈ [12,48,36,24], Avoid (level (y+256)) (level y)) x hx
  have p := g.ord j e
  rw [mul_comm u,mul_comm z,S_mul V h.pos.le,hs,mul_one] at p
  exact p

lemma cycle (hu : 0 < u) (hz : 0 < z) (hs : S V u z = 1)
    (h : Pay V (tagged t w 1) beam r) :
    Pay V (lanes t w u z) high (4*r) := by
  have p := (copy 12 (by decide) hu hz hs h).sum (copy 48 (by decide) hu hz hs h)
    (by decide +kernel)
  have q := p.sum (copy 36 (by decide) hu hz hs h) (by decide +kernel)
  have v := q.sum (copy 24 (by decide) hu hz hs h) (by decide +kernel)
  rwa [show 4*r = r+r+r+r by ring]

end Shannon.Flower.Mask.Pairs
