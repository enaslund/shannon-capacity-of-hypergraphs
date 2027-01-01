module

public import Shannon.ParityHole
public import Shannon.AxialIteration

@[expose] public section

/-!
# From parity masks to translated supports

Translate on both marked trits simultaneously. The second translation
direction is zero. Through the central word, an unshifted reading
forces equal masks. Through two copies of that word a nonzero shift
forces a word supported on the two marks. One of the two possibilities
is precisely the deleted word.
-/

noncomputable section
namespace Shannon.Parity.Shift
open Tensor Target Region Axial

def label (i : Role) : Digit := if i = 0 then 0 else if left i then 1 else 2
def cut (i : Role) : Prop := i = 4 ∨ i = 6

def member (D : Board) (J L : Mask) (i : Role) (x : Word) :=
  part D J (label i) x ∧ (cut i → x ≠ tip L)

def move (L : Mask) (a : Digit) (x : Word) : Word :=
  fun i => if i ∈ L then x i + a else x i

def Reads (D : Board) (L : Mask) (a : Digit) (x y z : Word) : Prop :=
  ∀ i, if i ∈ L then x i + y i + z i + a = 0
    else Site.reads (D i).trit (x i) (y i) (z i)

variable {D : Board} {J L : Mask} {x y z : Word} {i j k : Role} {a : Digit}

private lemma spin (h : Reads D L a x y z) : Reads D L a y z x := by
  intro r
  have e := h r
  split at e <;> rename_i b
  · rw [ite_eq_left b, show y r + z r + x r = x r + y r + z r by abel]
    exact e
  rw [ite_eq_right b]
  exact (by unfold Site.reads C3 S2 bit; decide :
    ∀ t u v w, Site.reads t u v w → Site.reads t v w u) _ _ _ _ e

private lemma original (M : Marked D J L) (h : Reads D L 0 x y z) :
    (arena D J).H x y z := by
  intro r
  have e := h r
  split at e
  next hr =>
    rw [Site.reads, ite_eq_left (M.unit r hr).1, C3]
    rwa [add_zero] at e
  exact e

private lemma empty (h : member D J L 0 x) : mask J x = ∅ := by
  have e : kind (mask J x) = 0 := h.1.2
  by_contra hn
  simp only [kind, ite_eq_right hn] at e
  split at e <;> contradiction

private lemma center_digit (h : member D J L 0 x) (r : ℕ) : x r = 2 := by
  by_contra hn
  have m : r ∈ mask J x := Finset.mem_filter.mpr ⟨(h.1.1 r hn).1, hn⟩
  rw [empty h] at m
  exact Finset.notMem_empty _ m

private lemma pair (M : Marked D J L) (hx : member D J L 0 x)
    (hy : member D J L j y) (hz : member D J L k z) (h : Reads D L 0 x y z) :
    left j = left k := by
  have t := same_mask (original M h) (empty hx)
  have e := hy.1.2.symm.trans ((congrArg kind t).trans hz.1.2)
  exact (by decide : ∀ j k, label j = label k → left j = left k) _ _ e

private lemma double (M : Marked D J L) (size : L.card = 2) {a : Axial.Shift}
    (hx : member D J L 0 x) (hy : member D J L 0 y) (hz : member D J L k z)
    (h : Reads D L a.1 x y z) : banned k a = false := by
  by_contra! bad
  have ne := (show ∀ k a, banned k a = true → a.1 ≠ 0 ∨ label k ≠ 0 by
    simp only [Prod.forall]; decide) k a (by simpa using bad)
  have digit (r) : z r = if r ∈ L then 2 - a.1 else 2 := by
    have e := h r
    rw [center_digit hx, center_digit hy] at e
    split at e <;> rename_i b
    · rw [ite_eq_left b]
      exact (by decide : ∀ u v : Digit, 2 + 2 + u + v = 0 → u = 2 - v) _ _ e
    rw [ite_eq_right b]
    exact (by unfold Site.reads S2 bit C3; decide :
      ∀ t u, Site.reads t 2 2 u → u = 2) _ _ e
  by_cases ha : a.1 = 0
  · have em : mask J z = ∅ := by
      ext r
      simp [mask, digit r, ha]
    exact (ne.resolve_left (not_not.mpr ha)) (hz.1.2.symm.trans (by rw [em]; rfl))
  have m : mask J z = L := by
    ext r
    by_cases hr : r ∈ L
    · simp [mask, digit r, hr, M.inc hr, ha]
    simp [mask, digit r, hr]
  have e : label k = 2 := hz.1.2.symm.trans (by
    have hh : L ≠ ∅ := fun h => by simp [h] at size
    rw [m, kind, ite_eq_right hh, size]; rfl)
  have both := (show ∀ k a, banned k a = true → label k = 2 → a.1 ≠ 0 →
      cut k ∧ a.1 = 2 by
    unfold cut; simp only [Prod.forall]; decide) k a (by simpa using bad) e ha
  apply hz.2 both.1
  funext r
  rw [digit, tip, both.2]
  rfl

theorem test (M : Marked D J L) (size : L.card = 2) {a : Axial.Shift}
    (hx : member D J L i x) (hy : member D J L j y) (hz : member D J L k z)
    (h : Reads D L a.1 x y z) : allow i j k a = true := by
  by_cases u : i = 0
  · subst i
    by_cases v : j = 0
    · subst j
      simp [allow, double M size hx hy hz h]
    by_cases w : k = 0
    · subst k
      simp [allow, v, double M size hz hx hy (spin (spin h))]
    by_cases t : a = 0
    · subst a
      simp [allow, v, w, pair M hx hy hz h]
    simp [allow, v, w, t]
  by_cases v : j = 0
  · subst j
    by_cases w : k = 0
    · subst k
      simp [allow, u, double M size hy hz hx (spin h)]
    by_cases t : a = 0
    · subst a
      simp [allow, u, w, pair M hy hz hx (spin h)]
    simp [allow, u, w, t]
  by_cases w : k = 0
  · subst k
    by_cases t : a = 0
    · subst a
      simp [allow, u, v, pair M hz hx hy (spin (spin h))]
    simp [allow, u, v, t]
  simp [allow, u, v, w]

private lemma read (M : Marked D J L) {a b c : Digit}
    (hx : member D J L i x) (hy : member D J L j y) (hz : member D J L k z)
    (h : ∀ r ∈ J, Site.reads (D r).trit (move L a x r) (move L b y r) (move L c z r)) :
    Reads D L (a + b + c) x y z := by
  intro r
  by_cases hr : r ∈ J
  · have e := h r hr
    by_cases m : r ∈ L
    · simp only [move, ite_eq_left m, (M.unit _ m).1, Site.reads, ite_true, C3] at e
      rw [ite_eq_left m, show x r + y r + z r + (a + b + c) = x r +
        a + (y r + b) + (z r + c) by abel]
      exact e
    simpa only [move, ite_eq_right m] using e
  have outside : ∀ w t, member D J L t w → w r = 2 := by
    intro w t e
    by_contra hn
    exact hr (e.1.1 r hn).1
  rw [ite_eq_right (mt (@M.inc _) hr), outside _ _ hy, outside _ _ hz, ← outside _ _ hx]
  exact refl D J x r

def arms (c p q u : ℝ) : Role → ℝ := ![c, p, p, p, q, u, q]

theorem start {V : Global cap} {p q u : ℝ} (M : Marked D J L) (size : L.card = 2)
    (X : Price V D J 1 p) (Z : Deleted V D J L 2 q) (Y : Price V D J 2 u) :
    Fit V (bill V D J) (arms 1 p q u) := by
  obtain ⟨G, f, hg, rel, wt⟩ := realize V D J
  let R : Supports G := {
    part := fun i a v => ∃ x, member D J L i x ∧ f (move L a.1 x) = v
    test := by
      rintro i j k a b c _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ e
      exact test M size hx hy hz (read M hx hy hz (rel _ _ _ e)) }
  refine ⟨G, R, ?_, hg.le⟩
  have h (i) : Has V (arena D J) (member D J L i) (arms 1 p q u i) := by
    fin_cases i
    · exact (center V D J).weaken fun _ e => ⟨e, by simp [cut]⟩
    · exact X.weaken fun _ e => ⟨e, by simp [cut]⟩
    · exact X.weaken fun _ e => ⟨e, by simp [cut]⟩
    · exact X.weaken fun _ e => ⟨e, by simp [cut]⟩
    · exact Z.weaken fun _ e => ⟨e.1, fun _ => e.2⟩
    · exact Y.weaken fun _ e => ⟨e, by simp [cut]⟩
    · exact Z.weaken fun _ e => ⟨e.1, fun _ => e.2⟩
  intro i a
  refine (h i).embed (fun x => f (move L a.1 x)) (fun x e => ⟨x, e, rfl⟩) ?_ ?_
  · intro x y z hx hy hz e
    have t := read M hx hy hz (rel _ _ _ e)
    rw [show a.1 + a.1 + a.1 = 0 from (by decide : ∀ i : Digit, i + i + i = 0) _] at t
    exact original M t
  · intro x _
    simp only [host, wt, arena]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ L
    · simp [Site.mass, (M.unit i hi).2]
    simp [move, hi]

end Shannon.Parity.Shift

/-!
## Ordered pairs after a limiting comparison

The six arms use just three prices. The punctured arm is needed for
the first reading of the pair, while the intact arm is still available
at the inner split. The two ordered positions may have different
weights. We pay for them at their common physical cost.
-/

namespace Shannon.Parity.Shift
open Tensor Target Axial Filter
open scoped Topology

structure Active (V : Global cap) (c h p q u : ℝ) : Prop where
  pos : 0 < c
  odd : 0 < p
  cut : 0 < q
  full : 0 < u
  limit : ∃ H P Q U : ℕ → ℝ, Tendsto H atTop (𝓝 (h / c)) ∧ Tendsto P atTop (𝓝 (p / c)) ∧
    Tendsto Q atTop (𝓝 (q / c)) ∧ Tendsto U atTop (𝓝 (u / c)) ∧
    ∀ᶠ n in atTop, Fit V (H n) (arms 1 (P n) (Q n) (U n))

variable {V : Global cap} {D : Board} {J L : Mask} {w l : ℕ} {B : Block}
  {c h p q u : ℝ}

theorem beginPairs (X : Claim V D w B J 1 l p) (Z : Hole V D w B J L 2 l q)
    (Y : Claim V D w B J 2 l u) : Active V (B.q ^ l) (bill V D J) p q u := by
  obtain ⟨f, hf, F⟩ := X.limit
  obtain ⟨g, hg, G⟩ := Z.limit
  obtain ⟨r, hr, R⟩ := Y.limit
  refine ⟨pow_pos B.pos l, X.pos, Z.pos, Y.pos,
    fun n => bill V D J * ((S V (B.ratio V n) 1) ^ n) ^ l, f, g, r, ?_, hf, hg, hr, ?_⟩
  · rw [div_eq_mul_inv, ← inv_pow]
    exact ((B.cost V).pow l).const_mul _
  filter_upwards [F, G, R, eventually_gt_atTop 0] with n a b e hn
  have marks : Marked (pad w D (B.ratio V n)) (span w J (l * n)) L := by
    refine ⟨fun _ t => Finset.mem_union.mpr (Or.inl (Z.marked.inc t)), ?_⟩
    intro i hi
    rw [pad, ite_eq_left (X.small _ (Z.marked.inc hi))]
    exact Z.marked.unit _ hi
  have t := start marks Z.size a b e
  rw [Block.ratio, pad_bill V D X.small (mul_pos (B.step_pos hn) (width_pos V)), pow_mul'] at t
  exact t

private lemma arm_limit {a b d e : ℝ} {A B D E : ℕ → ℝ}
    (x y : Axial.Contact V) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (f : Tendsto A atTop (𝓝 (a / c))) (g : Tendsto B atTop (𝓝 (b / c)))
    (r : Tendsto D atTop (𝓝 (d / c))) (s : Tendsto E atTop (𝓝 (e / c))) :
    Tendsto (fun n => Step.arm V x.v y.v 1 (A n) (B n) (D n) (E n)) atTop
      (𝓝 (Step.arm V x.v y.v c a b d e / c)) := by
  have hx := x.vp
  have h₁ := add_pos hb (mul_pos hx hc)
  have h₂ := add_pos he (mul_pos hx hc)
  simp only [Step.arm, mul_one]
  exact scaled_S hc
    (scaled_mul y.v (scaled_S hc (scaled_mul x.v f) (scaled_add x.v hc g) (mul_pos hx ha) h₁))
    (scaled_S hc (scaled_mul x.v r) (scaled_add x.v hc s) (mul_pos hx hd) h₂)
    (mul_pos y.vp (sp V h₁)) (sp V h₂)

theorem Active.step (t : Active V c h p q u) (x y : Axial.Contact V) :
    Active V c (h / (x.y * y.y))
      (Step.arm V x.v y.v c p u q p)
      (Step.arm V y.v x.v c q p p q)
      (Step.arm V y.v x.v c q p p u) := by
  obtain ⟨H, P, Q, U, hh, hp, hq, hu, f⟩ := t.limit
  refine ⟨t.pos, sp V (sp V (add_pos t.odd (mul_pos x.vp t.pos))),
    sp V (sp V (add_pos t.cut (mul_pos y.vp t.pos))),
    sp V (sp V (add_pos t.full (mul_pos y.vp t.pos))), fun n => H n / (x.y * y.y), _, _, _, ?_,
    arm_limit x y t.pos t.odd t.full t.cut t.odd hp hu hq hp,
    arm_limit y x t.pos t.cut t.odd t.odd t.cut hq hp hp hq,
    arm_limit y x t.pos t.cut t.odd t.odd t.full hq hp hp hu, ?_⟩
  · rw [div_right_comm]
    exact hh.div_const _
  filter_upwards [f] with n hn
  have a := hn.step x y
  have eq : Step.price V x.v y.v (arms 1 (P n) (Q n) (U n)) =
      arms 1 (Step.arm V x.v y.v 1 (P n) (U n) (Q n) (P n))
        (Step.arm V y.v x.v 1 (Q n) (P n) (P n) (Q n))
        (Step.arm V y.v x.v 1 (Q n) (P n) (P n) (U n)) := by
    funext i
    fin_cases i <;> rfl
  rw [eq] at a
  exact a

theorem Active.close (t : Active V c h p q u) : (p + q) / 2 + c * tail V ≤ h := by
  obtain ⟨H, P, Q, U, hh, hp, hq, _, f⟩ := t.limit
  have e := le_of_tendsto_of_tendsto (((hp.add hq).div_const 2).add_const (tail V)) hh (by
    filter_upwards [f] with n hn
    have s := hn.close
    change (P n + Q n) / 2 + 1 * tail V ≤ H n at s
    rwa [one_mul] at s)
  have hc := t.pos
  field_simp at e
  linarith only [e]

end Shannon.Parity.Shift
