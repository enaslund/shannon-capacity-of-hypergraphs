module

public import Shannon.Boost

@[expose] public section

/-!
# A row without a divided interval

There are three consecutive parts. At the bottom the next letter
may be restricted. In the middle we pay the full trial price. At
the top we pay for a test in the auxiliary subtree.
-/

namespace Shannon.Row.Law
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

variable {p : Law} {x l r : ℝ}

structure Clear (p : Law) : Prop where
  left : ∀ x, p.short x → -0.5 ≤ p.A x
  gap : ∀ x, p.short x → 3*p.d+3*p.D ≤ p.L x
  next : ∀ x, p.short x → ∀ r ∈ Ioo (p.A x) (p.A x+3*p.d),
    p.L r ≤ 1 ∧ p.Φ x r ∈ Ioo (3*p.D) 2
  fee : ∀ x, p.short x → ∀ r ∈ Ioo (p.b x-3*p.D) (p.b x), -0.5 < p.firstFee x r

lemma Clear.split (h : p.Clear) (hx : p.short x) : p.A x+3*p.d ≤ p.b x-3*p.D := by
  have hg := h.gap x hx
  unfold L at hg; linarith

def simple (hx : p.short x) : Frame p where
  a := p.A x
  J := p.L x
  W := 0
  V t := p.Φ x (p.A x+t)
  top := fun _ => 0
  ask := fun _ => 0
  last := fun _ => 0
  pos := le_rfl
  size := by norm_num
  wide := by linarith [hx.2]
  concave := by intros; linarith
  short := by intros; exfalso; linarith
  start := by rintro _ ⟨a,b⟩; linarith
  ends := by intros; linarith [hx.2]

lemma simple_right (hx : p.short x) : (simple hx).a + (simple hx).J = p.b x := by
  change p.A x + (p.b x-p.A x) = p.b x
  ring

lemma simple_V (hx : p.short x) (r) : (simple hx).V (r-(simple hx).a) = p.Φ x r := by
  simp [simple]

lemma Clear.good (h : p.Clear) (hx : p.short x) : (simple hx).Good p x := by
  refine ⟨⟨le_rfl,?_,(simple_right hx).le⟩,?_,?_,?_,?_,?_⟩
  · change -1/2 ≤ p.A x; linarith [h.left x hx]
  · intro r hr ht
    rw [simple_V]
    exact ⟨(h.next x hx r ⟨hr.1,ht⟩).1,le_rfl⟩
  · rintro _ ⟨hr,_⟩ hl; change _ < _ + 2*0 at hl; linarith
  · rintro _ ⟨_,hr⟩ hl; change _ < _ + p.L x at hr; linarith [hx.2]
  · rintro _ ⟨ha,hb⟩; change _ < 0 at hb; intro; linarith
  rintro _ ⟨_,hr⟩ hl
  change _ < _ + p.L x at hr
  change _ + 1 + 0 < _ at hl; linarith [hx.2]

def portion (p : Law) (H : Family) (x l r : ℝ) (A : Tree) :=
  p.A x+l < r ∧ p.charge H x r A

def shortened (p : Law) (F : Family) (x l : ℝ) := F x ∩ head ⁻¹' p.below x l

variable {H F : Family} [regime : Policy] {V : Prices} {B : Bid p} {a : ℝ}

lemma sub_shortened (m : p.Clear) (d : B.Context V H F) (hx : p.short x) :
    (simple hx).row p H F x (p.portion H x l) ⊆ p.shortened F x l := by
  intro X h
  refine ⟨?_,?_⟩
  · rw [d.fixed]
    exact Frame.sub_step (m.good hx).low le_rfl (fun _ _ k => k.2) h
  obtain ⟨r,hr,hk,hs,_⟩ := h
  exact ⟨r,⟨hk.1,hs.range.2.trans_eq (simple_right hx)⟩,hr.symm⟩

lemma OfferPortion {b : ℝ} (h : Offer V b (p.strict H x r)) (hr : p.A x+l < r) :
    Offer V b (Frame.attached (p.portion H x l) r) := by
  apply h.weaken
  intro X hX
  exact (continuousAt_fst.eventually (lt_mem_nhds hr)).and (Frame.attached_single hX)

abbrev stream (V : Prices) (H F : Family) (hx : p.short x) (l : ℝ) :=
  (simple hx).income V p H F x (p.portion H x l)

variable (m : p.Clear) (d : B.Context V H F) (h : B.Backed V F a) (ha : 0 ≤ a)
  (hx : p.short x) (hl : 0 ≤ l)
include m d h ha hx hl

lemma first_part (hr : r ∈ Ioo (p.A x+l) (p.A x+3*p.d)) :
    a*(B.main r-B.toll x r) ≤ stream V H F hx l r := by
  have hn := (m.next _ hx r ⟨by linarith [hr.1],hr.2⟩)
  have hb : r < p.b x-3*p.D := hr.2.trans_le (m.split hx)
  have hs : p.short r := ⟨by linarith [hr.1,m.left _ hx],hn.1⟩
  have hu : r ∈ Ioo (simple hx).a ((simple hx).a+(simple hx).J) := by
    rw [simple_right]; exact ⟨show p.A x < r by linarith [hr.1],by linarith [p.Dpos]⟩
  have hg := Frame.ordinary V (m.good hx) d.aux_mono d.fixed hu
    (by linarith [hu.2,show (simple hx).J ≤ 1 from hx.2])
    (show ContinuousAt (simple hx).V _ by unfold simple Φ; fun_prop)
    ((simple_V hx r).trans_lt hn.2.2)
  rw [simple_V] at hg
  have hv := Frame.receive V (show (0:ℝ) ≤ 1 by norm_num)
    (OfferPortion (strict_free V (G := H) (x := x) (e := p) (r := r) (by linarith)) hr.1) hg
  rw [one_mul] at hv
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (B.req_main _) le_rfl) ha) ((h.cut d hs hn.2.1).trans hv)

lemma later {b : ℝ} (hr : r ∈ Ioo (p.A x+l) (p.b x)) (ht : p.A x+3*p.d < r)
    (hp : 0 ≤ b) (o : Offer V b (p.strict H x r)) :
    b*(a*B.main r) ≤ stream V H F hx l r := by
  have hh : p.A x < r := by linarith [hr.1]
  have hu : r ∈ Ioo (simple hx).a ((simple hx).a+(simple hx).J) := by
    rw [simple_right]; exact ⟨hh,hr.2⟩
  have hg := Frame.plain V (m.good hx) d.aux_mono d.fixed hu
    (by linarith [hu.2,show (simple hx).J ≤ 1 from hx.2])
    (show p.A x + 2*0 < r by linarith) ht
  exact (mul_le_mul_of_nonneg_left (h.plain ha ((m.left x hx).trans_lt hh)) hp).trans
    (Frame.receive V hp (OfferPortion o hr.1) hg)

end
end Shannon.Row.Law
