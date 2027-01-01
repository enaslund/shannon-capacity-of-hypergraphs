module

public import Shannon.ActiveReduction

@[expose] public section

/-!
# Choosing a row in a binary flag system

Cut the flags whose lower space is hit. Try again on the flags whose
upper space is missed. No weak triple can cross between the two groups.

With the coefficient q / den d at rank d the expected total charge is
unchanged. A row missing every upper space gives exactly the original
charge, so we can discard these rows when choosing a good cut.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Flags
open scoped Classical BigOperators

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E] {G : Model β}
  {L : β → Flag E} {s : Finset β} {w : β → ℝ} {d : ℕ}

def den (d : ℕ) : ℝ := 1 - 1 / 2 ^ (d + 1)

lemma den_pos (d : ℕ) : 0 < den d :=
  sub_pos.mpr ((div_lt_one (by positivity : (0 : ℝ) < 2 ^ (d + 1))).mpr
    (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d)))

def front (a : Form E) (X : Flag E) : Prop := hit a X.1
def missed (a : Form E) (X : Flag E) : Prop := ¬hit a X.2

lemma System.exists_hit (h : System d G L s) {i : β} (hi : i ∈ s) :
    ∃ a : Form E, hit a (L i).2 := by
  have pos : 0 < 𝔼 a : Form E, ind (hit a (L i).2) := by
    rw [prob_hit (h.dims hi).2.2]
    exact den_pos d
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_lt_expect Finset.univ_nonempty pos
  exact ⟨a, by by_contra p; simp [ind, p] at ha⟩

lemma System.disjoint (h : System d G L s) (a : Form E) :
    Disjoint (keep L s (front a)) (keep L s (missed a)) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have hit' : hit a (L i).1 := (kept.mp hi).2
  exact (kept.mp hj).2 (hit'.mono (h.dims (kept.mp hi).1).1)

/-- Choose a row that preserves at least the average charge and makes progress. -/
theorem System.row (h : System (d + 1) G L s) (hs : s.Nonempty) (w : β → ℝ) (q : ℝ) :
    ∃ a : Form E, keep L s (missed a) ⊂ s ∧
      q / den (d + 1) * (∑ i ∈ s, w i) ≤
        q / den d * (∑ i ∈ keep L s (front a), w i) +
        q / den (d + 1) * (∑ i ∈ keep L s (missed a), w i) := by
  let A := q / den d
  let B := q / den (d + 1)
  have av : B * ∑ i ∈ s, w i =
      𝔼 a, (A * ∑ i ∈ keep L s (front a), w i + B * ∑ i ∈ keep L s (missed a), w i) := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
      mass_mean w L s front (fun _ hi => prob_hit (h.dims hi).2.1),
      mass_mean w L s missed (fun _ hi => prob_miss (h.dims hi).2.2)]
    have ha : A * den d = q := div_mul_cancel₀ _ (den_pos _).ne'
    have hb : B * den (d + 1) = q := div_mul_cancel₀ _ (den_pos _).ne'
    unfold den at ha hb
    rw [← mul_assoc A, ha, ← mul_assoc B, ← add_mul]
    exact congrArg (· * ∑ i ∈ s, w i) (by linarith only [hb])
  by_contra! bad
  refine (ne_of_gt ?_) av
  apply Finset.expect_lt
  · intro a _
    rcases (subset L s (missed a)).ssubset_or_eq with sub | eq
    · exact (bad a sub).le
    have empty : keep L s (front a) = ∅ := by
      have dis := h.disjoint a
      rw [eq] at dis
      exact disjoint_self.mp (dis.mono_right (subset _ _ _))
    rw [eq, empty, Finset.sum_empty, mul_zero, zero_add]
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨a, hit'⟩ := h.exists_hit hi
    exact ⟨a, Finset.mem_univ _, bad a ⟨subset _ _ _, fun e => (kept.mp (e hi)).2 hit'⟩⟩

theorem System.separate (h : System d G L s) {a : Form E} {i j k : β}
    (e : G.H i j k)
    (hi : i ∈ keep L s (front a) ∨ i ∈ keep L s (missed a))
    (hj : j ∈ keep L s (front a) ∨ j ∈ keep L s (missed a))
    (hk : k ∈ keep L s (front a) ∨ k ∈ keep L s (missed a)) :
    (i ∈ keep L s (front a) ∧ j ∈ keep L s (front a) ∧ k ∈ keep L s (front a)) ∨
    (i ∈ keep L s (missed a) ∧ j ∈ keep L s (missed a) ∧ k ∈ keep L s (missed a)) := by
  let X := keep L s (front a)
  let Y := keep L s (missed a)
  have mem {i} (p : i ∈ X ∨ i ∈ Y) : i ∈ s :=
    p.elim (subset _ _ _ ·) (subset _ _ _ ·)
  have uniform {i j k} (e : Edge (L i) (L j) (L k))
      (hi : i ∈ X ∨ i ∈ Y) (hj : j ∈ X ∨ j ∈ Y) (hk : k ∈ X ∨ k ∈ Y) :
      (i ∈ X ∧ j ∈ X ∧ k ∈ X) ∨ (i ∈ Y ∧ j ∈ Y ∧ k ∈ Y) := by
    have no {i j k} (e : Edge (L i) (L j) (L k)) (p : i ∈ Y) (q : j ∈ X) :=
      (kept.mp p).2 ((show hit a (L j).1 from (kept.mp q).2).mono e.next)
    have := no e
    have := no e.rotate
    have := no e.rotate.rotate
    grind only
  rcases h.edges (mem hi) (mem hj) (mem hk) e with ⟨rfl, rfl⟩ | g | g
  · exact hi.imp (fun p => ⟨p, p, p⟩) (fun p => ⟨p, p, p⟩)
  · exact uniform g hi hj hk
  · exact (uniform g hi hk hj).imp (fun p => ⟨p.1, p.2.2, p.2.1⟩) (fun p => ⟨p.1, p.2.2, p.2.1⟩)

end Shannon.Layer.Active
