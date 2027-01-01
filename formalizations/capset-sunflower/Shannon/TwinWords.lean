module

public import Shannon.TwinDelay
public import Shannon.ChainAxes
public import Shannon.TagSplit

@[expose] public section

/-!
# The contribution of the two tests at each rank

Fix a residue and a list of linear forms. A window contains the
eligible words at or above a given rank. The crossing lemma checks
which weak triples can meet both the lowest rank and the next window.

At the lowest rank we test the first row, the second row and the
two rows together. The weighted sum of the three costs is `reward`.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Word ι}
attribute [local instance high] choiceEq
variable {a : Fin 3} {A : Rows (Ambient ι j)}

def window (a : Fin 3) (A : Rows (Ambient ι j)) (n : ℕ) :=
  Finset.univ.filter fun x => res x = a ∧
    ((single x ∧ n ≤ (up x).val) ∨
      (binary x ∧ n ≤ (down x).val ∧ pick allowed (down x).val A (chart j x)))

lemma win : x ∈ window a A n ↔ res x = a ∧
    ((single x ∧ n ≤ (up x).val) ∨
      (binary x ∧ n ≤ (down x).val ∧ pick allowed (down x).val A (chart j x))) := by
  simp [window]

def group (a : Fin 3) (A : Rows (Ambient ι j)) (n : ℕ) (P Q : Test (Ambient ι j)) :=
  keep (chart j) (flags a n) (route (late P) (n + 2) A) ∪ keep (chart j) (marks a n) (pick Q n A)

variable {P Q : Test (Ambient ι j)}

lemma mem : x ∈ group a A n P Q ↔ res x = a ∧
    ((single x ∧ (up x).val = n ∧ route (late P) (n + 2) A (chart j x)) ∨
     (binary x ∧ (down x).val = n ∧ pick Q n A (chart j x))) := by
  simp only [group, Finset.mem_union, kept, in_flags, in_marks, up, down]
  tauto

omit [Finite E] in
lemma steps_mono {P Q : Test E} (e : ∀ A X, P A X → Q A X) {A : Rows E} {X : Flag E}
    (h : steps P r A X) : steps Q r A X := by
  induction r generalizing A X with
  | zero => exact e _ _ h
  | succ r ih => exact ⟨h.1, ih h.2⟩

lemma incl (e : ∀ B Z, Q B Z → allowed B Z) :
    group a A n P Q ⊆ window a A n := by
  intro i hi
  obtain ⟨f, t⟩ := mem.mp hi
  refine win.mpr ⟨f, t.imp (fun p => ⟨p.1, p.2.1.ge⟩) ?_⟩
  rintro ⟨q, g, h⟩
  rw [g]
  exact ⟨q, le_rfl, steps_mono (P := insert Q) (Q := insert allowed)
    (fun _ _ u => ⟨u.1, e _ _ u.2⟩) h⟩

lemma roll : window a A (n + 1) ⊆ window a A n := by
  intro i hi
  obtain ⟨e, h⟩ := win.mp hi
  exact win.mpr ⟨e, h.imp (fun p => ⟨p.1, by have := p.2; omega⟩)
    (fun p => ⟨p.1, by have := p.2.1; omega, p.2.2⟩)⟩

omit [Fintype ι] [DecidableEq ι] in
lemma clash (h : binary x) (s : single x) : False := by
  obtain ⟨i, hi⟩ := s
  exact h i ((hi i).2 rfl)

lemma disjoint : Disjoint (window a A (n + 1)) (group a A n P Q) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases (win.mp hi).2 with ⟨s, f⟩ | ⟨s, f, _⟩ <;>
    rcases (mem.mp hj).2 with ⟨t, g, _⟩ | ⟨t, g, _⟩
  · omega
  · exact clash t s
  · exact clash s t
  · omega

def FitsTest (a : Fin 3) (A : Rows (Ambient ι j)) (n d : ℕ) (s : Finset (Word ι)) : Prop :=
  ∀ ⦃i⦄, i ∈ s → i ∈ window a A n ∧ (single i → (up i).val = n →
    route (late (flagOne d)) (n + 2) A (chart j i))

lemma FitsTest.unite {s u : Finset (Word ι)} (p : FitsTest a A n d s) (q : FitsTest a A n d u) :
    FitsTest a A n d (s ∪ u) :=
  fun _ hi => (Finset.mem_union.mp hi).elim (fun h => p h) (fun h => q h)

lemma suffix : FitsTest a A n d (window a A (n + 1)) := by
  intro i hi
  refine ⟨roll hi, fun s f => ?_⟩
  rcases (win.mp hi).2 with ⟨_, p⟩ | ⟨t, _⟩
  · omega
  exact (clash t s).elim

lemma fits (q : ∀ B Z, Q B Z → allowed B Z) (p : ∀ B Z, P B Z → hit (B d) Z.2) :
    FitsTest a A n d (group a A n P Q) := by
  intro i hi
  refine ⟨incl q hi, fun s _ => ?_⟩
  rcases (mem.mp hi).2 with ⟨_, _, h⟩ | ⟨t, _⟩
  · generalize n + 2 = r at *
    generalize chart j i = X at *
    clear * - p h
    induction r generalizing X A with
    | zero => exact p _ _ h
    | succ r ih =>
      rw [route] at h ⊢
      exact h.imp_right fun x => ⟨x.1, ih _ x.2⟩
  exact (clash t s).elim

lemma crossing {s : Finset (Word ι)} {t : ℕ} (p : FitsTest a A n d s)
    (q : FitsTest a A n t (group a A n P Q))
    (dt : d = 0 ∧ t = 1 ∨ d = 1 ∧ t = 0) :
    Apart (words ι) (window a A (n + 1)) s (group a A n P Q) := by
  intro x y z hx hy hz e
  obtain ⟨rx, hx⟩ := win.mp hx
  obtain ⟨my, py⟩ := p hy
  obtain ⟨ry, hy'⟩ := win.mp my
  obtain ⟨rz, hz'⟩ := mem.mp hz
  rcases hx with ⟨sx, ex⟩ | ⟨sx, ex, px⟩ <;>
    rcases hy' with ⟨sy, ey⟩ | ⟨sy, ey, _⟩ <;>
    rcases hz' with ⟨sz, ez, _⟩ | ⟨sz, ez, _⟩
  · have h := ranks_equal sz sx sy (rot (rot e)) (rz.trans rx.symm)
    unfold up at ex ez; dsimp at ex ez; omega
  · rcases pair j sz sx sy (rot (rot e)) (rx.trans ry.symm) with ⟨f, _⟩ | ⟨f, _⟩ <;>
      unfold up at ex <;> unfold down at ez <;> dsimp at ex ez <;> omega
  · rcases pair j sy sz sx (rot e) (rz.trans rx.symm) with ⟨f, g, _⟩ | ⟨f, g, _⟩ <;>
      unfold up at ex ez <;> dsimp at ex ez <;> omega
  · exact no_mixed sy sz sx (rot e) (ry.trans rz.symm)
  · rcases pair j sx sy sz e (ry.trans rz.symm) with ⟨f, g, h⟩ | ⟨f, g, _⟩
    · have ne : (down x).val = n + 3 := by unfold up at ez; unfold down; dsimp at ez ⊢; omega
      have ny : (up y).val = n := by unfold up at ez ⊢; dsimp at ez ⊢; omega
      rw [ne] at px
      rcases dt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Below.conflict h px (py sy ny) ((q hz).2 sz ez) (fun _ _ h => h) (fun _ _ h => h)
      have h' : Below (chart j x) (chart j z) (chart j y) :=
        ⟨h.equal.symm, (sup_comm _ _).trans h.span, h.right, h.left⟩
      exact Below.conflict h' px ((q hz).2 sz ez) (py sy ny)
        (fun _ _ h => h) (fun _ _ h => h)
    · unfold up at ez; unfold down at ex; dsimp at ez ex; omega
  · exact no_mixed sz sx sy (rot (rot e)) (rz.trans rx.symm)
  · exact no_mixed sx sy sz e (rx.trans ry.symm)
  · obtain ⟨rfl, rfl⟩ := binary_diag sx sy sz e
    omega

/-- The successive splits of `Tags.nested` give these three coefficients. -/
def mix (a b c : ℝ) := 1 / 2 * a + 1 / 4 * b + 1 / 4 * c

omit [Finite E] in
lemma pass (d : ℕ) (h : d ≤ 1) (A : Rows E) (X : Flag E) :
    markOne d A X → allowed A X := by
  interval_cases d
  · exact Or.inl
  · exact Or.inr

omit [Finite E] in
lemma pass_two (A : Rows E) (X : Flag E) : markTwo A X → allowed A X :=
  fun h => Or.inl h.1

section
variable (V : Global cap) (w' : Word ι → ℝ)

def reward (a : Fin 3) (A : Rows (Ambient ι j)) (n : ℕ) :=
  mix (cost V (words ι) w' (group a A n (flagOne 0) (markOne 0)))
    (cost V (words ι) w' (group a A n (flagOne 1) (markOne 1)))
    (cost V (words ι) w' (group a A n flagTwo markTwo))

end

/-! ## Expected mass retained by the two-row test

A binary word in slot r passes the insertion test with probability
`ratio r`. A uniform lower bound on this probability gives `marksRate`.
The term `ordinary` averages the two possible gains for a word with
one exceptional letter. The lemma `flag_term` adds both contributions.
-/

variable {l : Slot ι}

variable {w' : Word ι → ℝ} {D R : ℕ → ℝ}

def ratio (r : ℕ) := 2 * dyad 6 * product 6 r

lemma ratio_low (r : ℕ) : 3969 / 131072 ≤ ratio r := by
  have e : (63 / 64 : ℝ) * (1 - 1 / 64 + dyad (6 + r)) ≤ product 6 r := by
    induction r with
    | zero => norm_num [product, dyad]
    | succ r ih =>
      have p := dyad_pos (6 + r)
      have h : 0 ≤ 1 - dyad (6 + r + 1) := sub_nonneg.mpr (dyad_le _)
      have l : dyad (6 + r) ≤ 1 / 64 :=
        one_div_le_one_div_of_le (by norm_num) ((by norm_num : (64 : ℝ) ≤ 2 ^ 6).trans
          (pow_le_pow_right₀ (by norm_num) (by omega)))
      rw [← Nat.add_assoc 6 r 1, product]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih h)
      rw [dyad_succ]
      linarith only [mul_le_mul_of_nonneg_right l p.le]
  unfold ratio
  rw [show dyad 6 = 1 / 64 by norm_num [dyad]]
  linarith only [e, dyad_pos (6 + r)]

def payout (V : Global cap) (j : ℕ) := markRate V j * ((1 - dyad j) * (1 - (dyad (j + 1)) ^ 2))

structure Inputs (E : Type) [AddCommGroup E] [Module F E] [Finite E] (V : Global cap)
    (k : ℕ) (D R : ℝ) : Prop where
  basic : ∀ d, d ≤ 1 → Plan k 4 V (flagOne (E := E) d) (markOne d) D (payout V 4)
  both : Plan k 4 V (flagTwo (E := E)) markTwo R (den 4 * payout V 3 + dyad 5 * payout V 4)

/-- An unused row hits with probability at least 31/32. Relative to
the base weight `u.x`, this is the extra weight a surviving flag earns. -/
def boost (u : Axial.Contact V) := 31 / 32 * (1 - u.x) / u.x

lemma boost_pos (u : Axial.Contact V) : 0 ≤ boost u :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr u.x_le)) u.xp.le

def ordinary (V : Global cap) (D R : ℕ → ℝ) (δ : ℝ) (k : ℕ) :=
  3 / 4 * gain V (D k) δ + 1 / 4 * gain V (R k) δ

def marksRate (V : Global cap) := (3969 / 131072) * (97 / 128 * payout V 4 + 31 / 128 * payout V 3)

variable {δ : ℝ}

omit [DecidableEq ι] in
lemma ordinary_pos (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k)) (hδ : 0 ≤ δ) (k : ℕ) :
    0 ≤ ordinary V D R δ k :=
  add_nonneg (mul_nonneg (by norm_num) (gain_pos V ((H k).basic 1 le_rfl).pos hδ))
    (mul_nonneg (by norm_num) (gain_pos V (H k).both.pos hδ))

def earned (V : Global cap) (D R : ℕ → ℝ) (δ : ℝ) (w : Word ι → ℝ) (x : Word ι) :=
  ordinary V D R δ (outsideSize ι (ones x).card) * w x

lemma contribution (hδ : 0 ≤ δ) {D p : ℝ} {P Q : Test (Ambient ι 4)}
    (H : Plan (outsideSize ι l.val) 4 V P Q D p)
    (hp : 0 ≤ p) (hw : ∀ i, 0 ≤ w' i) (hr : l.val + 4 < n) :
    gain V D δ * (∑ i ∈ flags a l.val, w' i) +
        p * (3969 / 131072) * (∑ i ∈ marks a l.val, w' i) ≤
      𝔼 A : Draw (Ambient ι 4) n, cost V (words ι)
        (bid (chart 4) (flags a l.val) (l.val + 2) (read A) w' δ) (group a (read A) l.val P Q) := by
  let k := outsideSize ι l.val
  have h := above ι 4 l.val a
  have f := mean hδ H h (scope ι 4 l.val a) hw hr
  have m := mass_mean w' (chart 4) (marks a l.val)
    (fun A : Draw (Ambient ι 4) n => eligible l.val (read A)) (p := ratio l.val)
    (fun _ hi => eligible_prob (j := 4) hr (h.dim hi))
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, m] at f
  rw [le_sub_iff_add_le] at f
  refine le_trans ?_ f
  rw [← mul_assoc p (ratio l.val)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (credit_le V H.pos hδ _) (Finset.sum_nonneg fun i _ => hw i))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ratio_low _) hp)
        (Finset.sum_nonneg fun i _ => hw i))

lemma flag_term (hδ : 0 ≤ δ) (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k))
    (hw : ∀ i, 0 ≤ w' i) (hr : l.val + 4 < n) :
    ∑ i ∈ flags a l.val, earned V D R δ w' i +
        marksRate V * (∑ i ∈ marks a l.val, w' i) ≤
      𝔼 A : Draw (Ambient ι 4) n, reward V
        (bid (chart 4) (flags a l.val) (l.val + 2) (read A) w' δ) a (read A) l.val := by
  let k := outsideSize ι l.val
  have eq : ∑ i ∈ flags a l.val, earned V D R δ w' i =
      ordinary V D R δ k * ∑ i ∈ flags a l.val, w' i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [earned, (in_flags.mp hi).2.2]
  rw [eq]
  have u (d : ℕ) (hd : d ≤ 1) := contribution hδ (a := a) (l := l) ((H k).basic d hd)
    (by unfold payout; norm_num [dyad, den]; linarith [(mark_bounds V 3).1,
      (mark_bounds V 4).1]) hw hr
  have z := contribution hδ (a := a) (l := l) (H k).both
    (by unfold payout; norm_num [dyad, den]; linarith [(mark_bounds V 3).1,
      (mark_bounds V 4).1]) hw hr
  have u₀ := u 0 (by decide)
  have u₁ := u 1 le_rfl
  simp only [reward, mix, Finset.expect_add_distrib, ← Finset.mul_expect]
  unfold ordinary marksRate
  norm_num [den, dyad] at u₀ u₁ z
  linarith only [u₀, u₁, z]

lemma marks_nonneg (V : Global cap) : 0 ≤ marksRate V := by
  norm_num [marksRate, payout, dyad]
  linarith [(mark_bounds V 3).1, (mark_bounds V 4).1]

end Shannon.Layer.Active.Chain.Twin
