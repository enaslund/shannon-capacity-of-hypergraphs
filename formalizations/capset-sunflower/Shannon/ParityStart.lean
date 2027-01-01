module

public import Shannon.ParityStep

@[expose] public section

/-!
# Initial comparisons for parity classes

All physical preimages of a fixed mask are independent. This provides
both prices on two sites and the summands in the triangle comparison.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region

variable {T : Graph} {V : Global T} {D : Board} {J M N : Mask} {i j : ℕ}
  {x y z : Word} {a b : ℝ}

def exactMask (D : Board) (J M : Mask) (x : Word) := Good D J x ∧ mask J x = M

lemma fixed (V : Global T) (D : Board) (h : M ⊆ J) :
    Has V (arena D J) (exactMask D J M) (∏ i ∈ M, (D i).total) := by
  induction J using Finset.induction_on generalizing M with
  | empty =>
    rw [Finset.subset_empty.mp h, Finset.prod_empty]
    exact (center V D ∅).weaken fun x hx => ⟨hx.1, by simp [mask]⟩
  | @insert i J hi ih =>
    by_cases e : i ∈ M
    · have sub : M.erase i ⊆ J := by
        intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (h hj)).resolve_left hne
      rw [← Finset.mul_prod_erase M (fun k => (D k).total) e]
      apply (present hi (fun _ e => e.1) (ih sub)).weaken
      intro x hx
      refine ⟨good_lift (fun _ e => e.1) hx, ?_⟩
      rw [mask_lift hi, hx.1, ite_eq_left rfl, hx.2.2.2, Finset.insert_erase e]
    · have sub : M ⊆ J := by
        intro j hj
        exact (Finset.mem_insert.mp (h hj)).resolve_left (by rintro rfl; contradiction)
      apply (absent hi (fun _ e => e.1) (ih sub)).weaken
      intro x hx
      refine ⟨good_lift (fun _ e => e.1) hx, ?_⟩
      rw [mask_lift hi, hx.1, ite_eq_right (by decide), hx.2.2.2]

lemma mem_mask (h : Good D J x) (i : ℕ) : i ∈ mask J x ↔ x i ≠ 2 :=
  ⟨fun e => (Finset.mem_filter.mp e).2, fun e => Finset.mem_filter.mpr ⟨(h i e).1, e⟩⟩

lemma mask_bit (hx : exactMask D J M x) (i : ℕ) :
    bit (x i) = if i ∈ M then 0 else 1 := by
  simp only [← hx.2, mem_mask hx.1, bit]
  split <;> simp_all

lemma project_mask {P} (hx : exactMask D J M x) (hy : exactMask D J N y)
    (hz : exactMask D J P z) (h : (arena D J).H x y z) (i : ℕ) :
    S2 (if i ∈ M then 0 else 1) (if i ∈ N then 0 else 1) (if i ∈ P then 0 else 1) := by
  rw [← mask_bit hx, ← mask_bit hy, ← mask_bit hz]
  exact projected (h i)

lemma disjoint_add (h : Disjoint M N) (hm : M.Nonempty) (hn : N.Nonempty)
    (A : Has V (arena D J) (exactMask D J M) a)
    (B : Has V (arena D J) (exactMask D J N) b)
    {p} (l : ∀ x, exactMask D J M x → p x) (r : ∀ x, exactMask D J N x → p x) :
    Has V (arena D J) p (a + b) := by
  refine pair (s := false) A B l r ?_
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hn
  let f := ![M, N]
  have label : ∀ u : Fin 2, ∀ w,
      ![exactMask D J M, exactMask D J N] u w → exactMask D J (f u) w := by
    intro u
    fin_cases u <;> exact fun _ e => e
  have pi : ∀ u, (if i ∈ f u then (0 : Fin 2) else 1) = u := by
    intro u
    fin_cases u <;> simp [f, hi, Finset.disjoint_left.mp h hi]
  have pj : ∀ u, (if j ∈ f u then (0 : Fin 2) else 1) = 1 - u := by
    intro u
    fin_cases u <;> simp [f, hj, Finset.disjoint_right.mp h hj]
  intro u v w x y z e g k s
  have t := project_mask (label _ _ e) (label _ _ g) (label _ _ k) s
  have a := t i
  have b := t j
  rw [pi, pi, pi] at a
  rw [pj, pj, pj] at b
  exact (by unfold split S2; decide :
    ∀ i j k, S2 i j k → S2 (1 - i) (1 - j) (1 - k) → split false i j k) u v w a b

lemma two_odd (V : Global T) (D : Board) (hi : i ≠ j) :
    Price V D {i, j} 1 ((D i).total + (D j).total) := by
  have A := fixed V D (show ({i} : Mask) ⊆ {i, j} by simp)
  have B := fixed V D (show ({j} : Mask) ⊆ {i, j} by simp)
  rw [Finset.prod_singleton] at A B
  refine disjoint_add (by simpa using hi) (by simp) (by simp) A B ?_ ?_
  all_goals
    intro x e
    exact ⟨e.1, by simp [e.2, kind]⟩

lemma edge (V : Global T) (D : Board) (hi : i ≠ j) (h : ({i, j} : Mask) ⊆ J) :
    Has V (arena D J) (exactMask D J {i, j}) ((D i).total * (D j).total) := by
  have A := fixed V D h
  rw [Finset.prod_pair hi] at A
  exact A

lemma edge_part (hi : i ≠ j) (a : exactMask D J {i, j} x) : part D J 2 x := by
  refine ⟨a.1, ?_⟩
  rw [a.2, kind, ite_eq_right (Finset.insert_nonempty ..).ne_empty, Finset.card_pair hi]
  decide

lemma two_even (V : Global T) (D : Board) (hi : i ≠ j) :
    Price V D {i, j} 2 ((D i).total * (D j).total) :=
  (edge V D hi (by rfl : ({i, j} : Mask) ⊆ {i, j})).weaken fun _ h => edge_part hi h

end Shannon.Parity

/-!
## A triangle comparison on three or four sites

With no position present exactly once, three two-element masks
are either identical or the three edges of a triangle. Opposite edges
in the complete graph on four vertices have the same color. Each
color class contributes the sum of the weights of its edges.
-/

namespace Shannon.Parity
open Tensor Target Region

private abbrev Label := Fin 3 × Bool

private def ends : Label → Fin 4 × Fin 4
  | (i, false) => ![(0, 1), (0, 2), (1, 2)] i
  | (i, true)  => ![(2, 3), (1, 3), (0, 3)] i

private def flag (t : Fin 4) (l : Label) : Fin 2 :=
  if t = (ends l).1 ∨ t = (ends l).2 then 0 else 1

private theorem triangle :
    ∀ a b c : Label, (∀ t, S2 (flag t a) (flag t b) (flag t c)) → C3 a.1 b.1 c.1 := by
  unfold S2 C3
  decide +kernel

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {a : Fin 4 → ℕ}

private def colored (a : Fin 4 → ℕ) (D : Board) (J : Mask) (i : Digit) (x : Word) :=
  ∃ b, exactMask D J {a (ends (i, b)).1, a (ends (i, b)).2} x

private lemma check (ha : Function.Injective a) {l : Label} {x : Word}
    (h : exactMask D J {a (ends l).1, a (ends l).2} x) (t : Fin 4) :
    bit (x (a t)) = flag t l := by
  simp only [mask_bit h, Finset.mem_insert, Finset.mem_singleton, ha.eq_iff, flag]

private lemma colored_gate (ha : Function.Injective a) {w : Digit → ℝ}
    (P : ∀ i, Has V (arena D J) (colored a D J i) (w i)) :
    Price V D J 2 (ternary.price V w) := by
  refine combine _ (refl D J) ternary P ?_ ?_
  · rintro i x ⟨b, h⟩
    have ne : ∀ l : Label, (ends l).1 ≠ (ends l).2 := by decide
    exact edge_part (ha.ne (ne (i, b))) h
  · rintro i j k x y z ⟨u, hx⟩ ⟨v, hy⟩ ⟨w, hz⟩ h
    apply triangle (i, u) (j, v) (k, w)
    intro t
    rw [← check (l := (i, u)) ha hx, ← check (l := (j, v)) ha hy,
      ← check (l := (k, w)) ha hz]
    exact projected (h (a t))

private lemma one_edge (V : Global T) (D : Board) (ha : Function.Injective a)
    (i : Digit) (u v : Fin 4) (he : ends (i, false) = (u, v))
    (h : ({a u, a v} : Mask) ⊆ J) :
    Has V (arena D J) (colored a D J i) ((D (a u)).total * (D (a v)).total) := by
  have hn : (ends (i, false)).1 ≠ (ends (i, false)).2 :=
    (by decide : ∀ l : Label, (ends l).1 ≠ (ends l).2) _
  rw [he] at hn
  apply (edge V D (ha.ne hn) h).weaken
  intro x hx
  exact ⟨false, by rw [he]; exact hx⟩

private lemma two_edges (V : Global T) (D : Board) (ha : Function.Injective a)
    (i : Digit) (s t u v : Fin 4)
    (he : ends (i, false) = (s, t)) (hf : ends (i, true) = (u, v))
    (h : ({a s, a t} : Mask) ⊆ J) (g : ({a u, a v} : Mask) ⊆ J) :
    Has V (arena D J) (colored a D J i)
      ((D (a s)).total * (D (a t)).total + (D (a u)).total * (D (a v)).total) := by
  have hn := (by decide : ∀ i : Digit, ∀ s t u v : Fin 4,
    ends (i, false) = (s, t) → ends (i, true) = (u, v) →
    s ≠ t ∧ u ≠ v ∧ s ≠ u ∧ s ≠ v ∧ t ≠ u ∧ t ≠ v) i s t u v he hf
  rcases hn with ⟨hst, huv, hsu, hsv, htu, htv⟩
  refine disjoint_add ?_ (by simp) (by simp) (edge V D (ha.ne hst) h)
    (edge V D (ha.ne huv) g) ?_ ?_
  · simp [Finset.disjoint_left, ha.eq_iff, hsu, hsv, htu, htv]
  · exact fun x hx => ⟨false, by rw [he]; exact hx⟩
  · exact fun x hx => ⟨true, by rw [hf]; exact hx⟩

theorem three (V : Global T) (D : Board) {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Price V D {i, j, k} 2 (K V ((D i).total * (D j).total)
      ((D i).total * (D k).total) ((D j).total * (D k).total)) := by
  let a : Fin 4 → ℕ := ![i, j, k, i + j + k + 1]
  have ha : Function.Injective a := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [a] <;> omega
  apply colored_gate ha
  intro l
  fin_cases l
  · exact one_edge V D ha 0 0 1 rfl (by simp [a])
  · exact one_edge V D ha 1 0 2 rfl (by simp [a])
  · exact one_edge V D ha 2 1 2 rfl (by simp [a])

theorem four (V : Global T) (D : Board) {i j k l : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Price V D {i, j, k, l} 2
      (K V ((D i).total * (D j).total + (D k).total * (D l).total)
        ((D i).total * (D k).total + (D j).total * (D l).total)
        ((D i).total * (D l).total + (D j).total * (D k).total)) := by
  let a : Fin 4 → ℕ := ![i, j, k, l]
  have ha : Function.Injective a := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [a] <;> omega
  rw [add_comm ((D i).total * (D l).total)]
  apply colored_gate ha
  intro n
  fin_cases n
  · exact two_edges V D ha 0 0 1 2 3 rfl rfl (by simp [a, Finset.subset_iff])
      (by simp [a, Finset.subset_iff])
  · exact two_edges V D ha 1 0 2 1 3 rfl rfl (by simp [a, Finset.subset_iff])
      (by simp [a, Finset.subset_iff])
  · exact two_edges V D ha 2 1 2 0 3 rfl rfl (by simp [a, Finset.subset_iff])
      (by simp [a, Finset.subset_iff])

end Shannon.Parity
