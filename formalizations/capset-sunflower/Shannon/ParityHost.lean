module

public import Shannon.RegionNode

@[expose] public section

/-!
# Adding one position to the parity classes

An ordered site has one present letter and a ternary site has two.
The absent letter always has weight one. We work with a common set of
positions for both prices, so the two recursions may eliminate the
positions in different orders. Only the restriction to the finite set
of active positions needs to be paid for.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region
open scoped NNReal

abbrev Digit := Fin 3
abbrev Word := ℕ → Digit
abbrev Mask := Finset ℕ

structure Site where
  trit : Bool
  weight : ℝ
  pos : 0 < weight

abbrev Board := ℕ → Site

def bit (a : Digit) : Fin 2 := if a = 2 then 1 else 0

def Site.reads (t : Bool) (a b c : Digit) :=
  if t then C3 a b c else S2 (bit a) (bit b) (bit c)

def Site.mass (s : Site) (a : Digit) : ℝ := if a = 2 then 1 else s.weight
def Site.total (s : Site) := if s.trit then 2 * s.weight else s.weight

lemma Site.positive (s : Site) : 0 < s.total := by
  have := s.pos
  unfold total
  split <;> positivity

def Site.fee {T} (s : Site) (V : Global T) :=
  if s.trit then K V s.weight s.weight 1 else S V s.weight 1

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {x y z : Word}

def arena (D : Board) (J : Mask) : Host Word :=
  ⟨fun x y z => ∀ i, Site.reads (D i).trit (x i) (y i) (z i),
    fun x => ∏ i ∈ J, (D i).mass (x i)⟩

lemma refl (D : Board) (J : Mask) (x : Word) : (arena D J).H x x x :=
  fun i => (by unfold Site.reads C3 S2 bit; decide :
    ∀ t d, Site.reads t d d d) _ _

def Good (D : Board) (J : Mask) (x : Word) : Prop :=
  ∀ i, x i ≠ 2 → i ∈ J ∧ (x i = 0 ∨ (D i).trit)

def mask (J : Mask) (x : Word) : Mask := J.filter (fun i => x i ≠ 2)

def kind (m : Mask) : Digit :=
  if m = ∅ then 0 else if m.card % 2 = 1 then 1 else 2

def part (D : Board) (J : Mask) (i : Digit) (x : Word) :=
  Good D J x ∧ kind (mask J x) = i

def bill (V : Global T) (D : Board) (J : Mask) := ∏ i ∈ J, (D i).fee V

lemma projected {t a b c} (h : Site.reads t a b c) : S2 (bit a) (bit b) (bit c) :=
  (by unfold Site.reads C3 S2 bit; decide :
    ∀ t a b c, Site.reads t a b c → S2 (bit a) (bit b) (bit c)) _ _ _ _ h

lemma same_mask (h : (arena D J).H x y z) (he : mask J x = ∅) :
    mask J y = mask J z := by
  ext i
  by_cases hi : i ∈ J
  · have hx : x i = 2 := by
      by_contra hn
      exact Finset.notMem_empty i (he ▸ (show i ∈ mask J x from Finset.mem_filter.mpr ⟨hi, hn⟩))
    have e := projected (h i)
    rw [hx] at e
    simpa only [mask, Finset.mem_filter, hi, true_and] using
      (show ∀ a b, S2 (bit 2) (bit a) (bit b) → (a ≠ 2 ↔ b ≠ 2) by
        unfold S2 bit; decide) _ _ e
  · simp [mask, hi]

lemma signs {i j k} (a : part D J i x) (b : part D J j y) (c : part D J k z)
    (h : (arena D J).H x y z) : Ak 2 i j k := by
  have spin : ∀ {x y z}, (arena D J).H x y z → (arena D J).H y z x := by
    intro u v w e l
    exact (by unfold Site.reads C3 S2 bit; decide :
      ∀ t a b c, Site.reads t a b c → Site.reads t b c a) _ _ _ _ (e l)
  have empty : ∀ {m}, kind m = 0 → m = ∅ := by
    intro m e
    by_contra hn
    simp only [kind, ite_eq_right hn] at e
    split at e <;> contradiction
  rw [← a.2, ← b.2, ← c.2]
  by_cases hx : kind (mask J x) = 0
  · exact Or.inr (Or.inr (Or.inl ⟨hx, congrArg kind (same_mask h (empty hx))⟩))
  by_cases hy : kind (mask J y) = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, congrArg kind (same_mask (spin h) (empty hy)).symm⟩)))
  by_cases hz : kind (mask J z) = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hz,
      congrArg kind (same_mask (spin (spin h)) (empty hz))⟩)))
  exact Or.inr (Or.inl ⟨hx, hy, hz⟩)

lemma center (V : Global T) (D : Board) (J : Mask) : Has V (arena D J) (part D J 0) 1 := by
  apply point (x := fun _ => 2) _ zero_lt_one
  · simp [arena, Site.mass]
  · simp [part, Good, mask, kind]

private lemma siteGraph (V : Global T) (s : Site) :
    ∃ (G : Graph) (f : Digit → G.val.Letter), V.val G = s.fee V ∧
      (∀ a b c, G.val.H (f a) (f b) (f c) → Site.reads s.trit a b c) ∧
      ∀ a, (G.val.mass (f a) : ℝ) = s.mass a := by
  have hw := s.pos
  unfold Site.fee
  split
  next ht =>
    rw [K, ternary.eq V (show ∃ i, 0 < ![s.weight, s.weight, (1 : ℝ)] i from ⟨2, zero_lt_one⟩)]
    refine ⟨_, id, rfl, ?_, ?_⟩
    · intro a b c h
      rw [Site.reads, ite_eq_left ht]
      exact h
    · intro a
      change ((![s.weight, s.weight, (1 : ℝ)] a).toNNReal : ℝ) = _
      fin_cases a <;> simp [Site.mass, Real.coe_toNNReal _ hw.le]
  next ht =>
    rw [S, ordered.eq V (show ∃ i, 0 < ![s.weight, (1 : ℝ)] i from ⟨1, zero_lt_one⟩)]
    refine ⟨_, bit, rfl, ?_, ?_⟩
    · intro a b c h
      rw [Site.reads, ite_eq_right ht]
      exact h
    · intro a
      change ((![s.weight, (1 : ℝ)] (bit a)).toNNReal : ℝ) = _
      fin_cases a <;> simp [bit, Site.mass, Real.coe_toNNReal _ hw.le]

lemma fee_pos (V : Global T) (s : Site) : 0 < s.fee V := by
  obtain ⟨G, _, e, _⟩ := siteGraph V s
  exact e ▸ V.pos G

lemma realize (V : Global T) (D : Board) (J : Mask) :
    ∃ (G : Graph) (f : Word → G.val.Letter), V.val G = bill V D J ∧
      (∀ x y z, G.val.H (f x) (f y) (f z) →
        ∀ i ∈ J, Site.reads (D i).trit (x i) (y i) (z i)) ∧
      ∀ x, (G.val.mass (f x) : ℝ) = (arena D J).w x := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨Binary.atom 1 zero_lt_one, fun _ => (), ?_, by simp, ?_⟩
    · simp [Binary.atom_price, bill]
    · intro x
      change (((1 : ℝ).toNNReal) : ℝ) = _
      simp [arena]
  | @insert i J hi ih =>
    obtain ⟨A, f, ha, ra, wa⟩ := siteGraph V (D i)
    obtain ⟨B, g, hb, rb, wb⟩ := ih
    refine ⟨Signed.product A B, fun x => (f (x i), g x), ?_, ?_, ?_⟩
    · rw [V.multiply A B _ rfl, ha, hb]
      simp only [bill, Finset.prod_insert hi]
    · intro x y z h j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ra _ _ _ h.1
      exact rb _ _ _ h.2 j hj
    · intro x
      change ((A.val.mass (f (x i)) * B.val.mass (g x) : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_mul, wa, wb]
      simp only [arena, Finset.prod_insert hi]

end Shannon.Parity

/-!
## Adjoining a position to a mask

At a ternary position the two present letters form an independent
pair. We can take them together, or keep the two lifts separate for
a ternary comparison.
-/

namespace Shannon.Parity
open Tensor Target Region

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {j : ℕ}
  {p : Word → Prop} {a : ℝ} {x y z : Word} {l : Digit}

def clear (j : ℕ) (x : Word) := Function.update x j 2

def paint (D : Board) (j : ℕ) (t : Digit) (p : Word → Prop) (x : Word) :=
  x j = t ∧ (t = 2 ∨ t = 0 ∨ (D j).trit) ∧ p (clear j x)

def lift (D : Board) (j : ℕ) (u : Fin 2) (p : Word → Prop) (x : Word) :=
  bit (x j) = u ∧ (x j = 2 ∨ x j = 0 ∨ (D j).trit) ∧ p (clear j x)

lemma paint.bit_eq {t : Digit} (h : paint D j t p x) : lift D j (bit t) p x := by
  unfold lift
  rw [h.1]
  exact ⟨rfl, h.2⟩

lemma clear_reads (j : ℕ) (h : (arena D (insert j J)).H x y z) :
    (arena D J).H (clear j x) (clear j y) (clear j z) := by
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [clear, Function.update_self] using (refl D J (fun _ => 2) j)
  simpa only [clear, Function.update_of_ne hi] using h i

lemma paint_price (hj : j ∉ J) {t : Digit} (ht : t = 2 ∨ t = 0 ∨ (D j).trit)
    (hp : ∀ x, p x → Good D J x) (A : Has V (arena D J) p a) :
    Has V (arena D (insert j J)) (paint D j t p) ((D j).mass t * a) := by
  have outside : ∀ x, p x → x j = 2 := by
    intro x hx
    by_contra hn
    exact hj (hp x hx j hn).1
  have h : 0 < (D j).mass t := by
    unfold Site.mass
    split
    · exact zero_lt_one
    · exact (D j).pos
  refine A.scaled h (fun x => Function.update x j t) ?_ ?_ ?_
  · intro x hx
    refine ⟨Function.update_self .., ht, ?_⟩
    simpa only [clear, Function.update_idem, ← outside x hx, Function.update_eq_self] using hx
  · intro x y z hx hy hz e i
    by_cases hi : i = j
    · subst i
      rw [outside y hy, outside z hz, ← outside x hx]
      exact refl D J x j
    simpa only [Function.update_of_ne hi] using e i
  · intro x _
    simp only [arena, Finset.prod_insert hj, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

lemma present (hj : j ∉ J) (hp : ∀ x, p x → Good D J x)
    (A : Has V (arena D J) p a) :
    Has V (arena D (insert j J)) (lift D j 0 p) ((D j).total * a) := by
  have H := paint_price hj (t := 0) (Or.inr (Or.inl rfl)) hp A
  change Has _ _ _ ((D j).weight * a) at H
  rw [Site.total]
  split
  next h =>
    have B := paint_price hj (t := 1) (Or.inr (Or.inr h)) hp A
    change Has _ _ _ ((D j).weight * a) at B
    rw [two_mul, add_mul]
    refine pair (s := false) H B (fun _ e => e.bit_eq) (fun _ e => e.bit_eq) ?_
    have label : ∀ u : Fin 2, ∀ w,
        ![paint D j 0 p, paint D j 1 p] u w → w j = ![(0 : Digit), 1] u := by
      intro u w
      fin_cases u <;> exact fun e => e.1
    intro u v w x y z e f g r
    have t := r j
    rw [label _ _ e, label _ _ f, label _ _ g, h] at t
    exact (by unfold Site.reads split C3 S2; decide :
      ∀ u v w : Fin 2, Site.reads true (![0, 1] u) (![0, 1] v) (![0, 1] w) →
        split false u v w) _ _ _ t
  next => exact H.weaken fun _ e => e.bit_eq

lemma absent (hj : j ∉ J) (hp : ∀ x, p x → Good D J x)
    (A : Has V (arena D J) p a) :
    Has V (arena D (insert j J)) (lift D j 1 p) a := by
  have h := paint_price hj (t := 2) (Or.inl rfl) hp A
  rw [show (D j).mass 2 = 1 by rfl, one_mul] at h
  exact h.weaken fun _ e => e.bit_eq

lemma good_lift {u} (hp : ∀ x, p x → Good D J x) (h : lift D j u p x) :
    Good D (insert j J) x := by
  intro i hi
  by_cases he : i = j
  · subst i
    exact ⟨Finset.mem_insert_self .., h.2.1.resolve_left hi⟩
  have H := hp _ h.2.2 i
  simp only [clear, Function.update_of_ne he] at H
  exact ⟨Finset.mem_insert_of_mem (H hi).1, (H hi).2⟩

lemma mask_lift (hj : j ∉ J) (x : Word) :
    mask (insert j J) x = if bit (x j) = 0 then insert j (mask J (clear j x))
      else mask J (clear j x) := by
  ext i
  by_cases he : i = j
  · subst i
    by_cases h : x j = 2 <;> simp [mask, bit, h, hj]
  split <;> simp only [mask, Finset.mem_insert, he, false_or] <;>
    rw [Finset.mem_filter, Finset.mem_filter, clear, Function.update_of_ne he] <;> simp [he]

def next (t : Fin 2) (i : Digit) : Digit :=
  if t = 0 then (if i = 1 then 2 else 1) else i

lemma part_lift {u} (hj : j ∉ J) (h : lift D j u (part D J l) x) :
    part D (insert j J) (next u l) x := by
  refine ⟨good_lift (fun _ e => e.1) h, ?_⟩
  rw [mask_lift hj, h.1, ← h.2.2.2, next]
  split
  · have h' : j ∉ mask J (clear j x) := fun e => hj (Finset.mem_of_mem_filter j e)
    rw [kind, ite_eq_right (Finset.insert_nonempty ..).ne_empty, Finset.card_insert_of_notMem h']
    generalize mask J (clear j x) = M
    by_cases he : M = ∅
    · subst M
      decide
    rw [kind, ite_eq_right he]
    rcases (show M.card % 2 = 0 ∨ M.card % 2 = 1 by omega) with h | h
    · simp [h, show (M.card + 1) % 2 = 1 by omega]
    · simp [h, show (M.card + 1) % 2 = 0 by omega]
  · rfl

end Shannon.Parity
