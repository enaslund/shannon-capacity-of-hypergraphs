module

public import F5Four.Marks

/-! # Recovery from a pair of tests on each opposite pair -/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset

/-- The two blocks use the same shift and can pass a common row at each site. -/
def Paired (a c : Block) : Prop :=
  ∃ (P : Tags) (A : Marked a P) (G : Marked c P),
    ∀ i, PairTest i (P i) (A.mode i) (G.mode i) (extendY a.y i) (extendY c.y i)

variable {a b c d : Block} {P T : Tags}
    (l : Frame a b c d) (A : Marked a P) (B : Marked b T) (G : Marked c P) (D : Marked d T)

private lemma cover_two (i j k t : Site)
    (u : i ≠ j → i ≠ k → i ≠ t → False) (v : j ≠ i → j ≠ k → j ≠ t → False)
    (w : k ≠ i → k ≠ j → k ≠ t → False) (s : t ≠ i → t ≠ j → t ≠ k → False) :
    ∃ p q, p ≠ q ∧ (i = p ∨ i = q) ∧ (j = p ∨ j = q) ∧
      (k = p ∨ k = q) ∧ (t = p ∨ t = q) := by
  by_cases e : i = j
  · by_cases f : i = k
    · obtain ⟨q, h⟩ := exists_ne i
      exact ⟨i, q, by grind⟩
    exact ⟨i, k, by grind⟩
  exact ⟨i, j, by grind⟩

include l in
private lemma positions (h : b.x - a.x = 0) :
    ∃ i j, i ≠ j ∧ (A.i = i ∨ A.i = j) ∧ (B.i = i ∨ B.i = j) ∧
      (G.i = i ∨ G.i = j) ∧ (D.i = i ∨ D.i = j) := by
  have g k := (jumps A B G D k).symm.trans (l.odd h k)
  have e : (3 : F) ≠ 0 := by decide
  apply cover_two
  · intro x y z
    simpa [third, Marked.jump, x, y, z, A.ne] using g A.i
  · intro x y z
    simpa [third, Marked.jump, x, y, z, B.ne, e] using g B.i
  · intro x y z
    simpa [third, Marked.jump, x, y, z, G.ne] using g G.i
  · intro x y z
    simpa [third, Marked.jump, x, y, z, D.ne, e] using g D.i

private lemma opposite (a b : Y) {i j : Site} (h : i ≠ j)
    (e : ∀ k, k ≠ i → k ≠ j → extendY b k - extendY a k = 0) :
    extendY b i - extendY a i = -(extendY b j - extendY a j) := by
  have r : ∑ k, (extendY b k - extendY a k) = 0 := by rw [sum_sub_distrib, sumY, sumY, sub_zero]
  rw [← sum_subset (subset_univ ({i, j} : Finset Site)) (by
    intro k _ hk; simp at hk; exact e k hk.1 hk.2), sum_pair h] at r
  exact add_eq_zero_iff_eq_neg.mp r

private lemma transport {a b c d : F} {E H : Prop} (P : Tags)
    (s : Aligned a b c d E) (he : E → H) :
    Aligned (twist P a) (twist P b) (twist P c) (twist P d) H := by
  simp only [Aligned, twist_sq, (twist_inj P).eq_iff]
  exact ⟨s.1, s.2.1, fun h => ⟨(s.2.2 h).1, (s.2.2 h).2.1, fun g => he ((s.2.2 h).2.2 g)⟩⟩

private lemma two_site {i j : Site} (g : i ≠ j)
    (u : A.i = i ∨ A.i = j) (v : B.i = i ∨ B.i = j)
    (w : G.i = i ∨ G.i = j) (s : D.i = i ∨ D.i = j)
    (ep : ∀ k, k ≠ i → k ≠ j → P k = T k)
    (r : Local.Result (A.restrict i j) (B.restrict i j) (G.restrict i j) (D.restrict i j)) :
    Ordered a b c d := by
  have eq : cut P i j = cut T i j := by
    funext k
    unfold cut
    split
    · rfl
    exact ep k (by grind) (by grind)
  unfold Ordered
  rw [A.trim g, B.trim g, G.trim g, D.trim g, ← eq]
  refine transport _ r ?_
  intro h
  have val (k : Site) : Local.Agree (a.e k) (b.e k) (c.e k) (d.e k) := by
    by_cases ki : k = i
    · subst k; exact h.1
    by_cases kj : k = j
    · subst k; exact h.2
    rw [A.off k (by grind), B.off k (by grind), G.off k (by grind), D.off k (by grind), ep k ki kj]
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨funext fun k => (val k).1, funext fun k => (val k).2.1, funext fun k => (val k).2.2⟩

theorem recovery (f : Line a.word b.word c.word d.word) (ha : Paired a c) (hb : Paired b d) :
    Recovers Block.u Block.v a b c d := by
  obtain ⟨P, A, G, h⟩ := ha
  obtain ⟨T, B, D, r⟩ := hb
  have l := frame f
  refine l.recovers ?_ A.key_ne B.key_ne
  rcases cubic_cases l A B G D with hx|e
  · obtain ⟨i, j, ij, u, v, w, s⟩ := positions l A B G D hx
    have t (k : Site) := tested ((l.ly.map extendY).apply k) (h k) (r k)
    have off (k : Site) (ki : k ≠ i) (kj : k ≠ j) :
        P k = T k ∧ extendY b.y k - extendY a.y k = 0 := by
      have e := l.even hx k
      rw [A.off k (by grind), B.off k (by grind), G.off k (by grind), D.off k (by grind),
        (show ∀ a b : F, -2 * gap a b a b = a - b by decide +kernel)] at e
      have q : possible (P k) (T k) (P k - T k) 0 0 0 0 := by
        have a0 : k ≠ A.i := by grind
        have b0 : k ≠ B.i := by grind
        have c0 : k ≠ G.i := by grind
        have d0 : k ≠ D.i := by grind
        simpa only [e, Marked.mode, ite_eq_right a0, ite_eq_right b0,
          ite_eq_right c0, ite_eq_right d0] using t k
      have z := unmarked _ _ q
      rw [z, sub_self, dist_zero] at e
      exact ⟨z, e⟩
    have d0 := opposite a.y b.y ij (fun k ki kj => (off k ki kj).2)
    have de := congrArg dist d0
    rw [dist_neg] at de
    have e := de
    rw [l.even hx i, l.even hx j] at e
    apply two_site A B G D ij u v w s fun k ki kj => (off k ki kj).1
    refine Local.recover (A.mem ij u) (B.mem ij v) (G.mem ij w) (D.mem ij s)
      (l.odd hx i) (l.odd hx j) (mul_left_cancel₀ (by decide : (-2 : F) ≠ 0) e) ?_ ?_
    · simpa only [Marked.restrict, l.even hx i] using t i
    · simpa only [Marked.restrict, ← de, l.even hx i] using t j
  exact e

end Shannon.Four
