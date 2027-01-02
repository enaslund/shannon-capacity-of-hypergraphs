module

public import F5Lines.Search

/-!
# The finite marker check

In sorted order, each marked row uses either the previous column or
the next column. There are sixteen patterns for five marked rows.
For the pattern with five different columns we split the third-column
list into batches to bound peak memory.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark

set_option maxHeartbeats 20000000

def next (i : ℕ) := [i, i+1]

private theorem repeated :
    ((next 0).all fun a => (next a).all fun b => (next b).all fun c =>
      (next c).all fun d => d == 4 || search ![0, a, b, c, d]) = true := by decide +kernel

private def batch (s : List ℕ) := matchAll 1 2 s (entries 8) (entries 16)

private theorem part₁ : batch ((entries 4).take 5) = true := by decide +kernel
private theorem part₂ : batch (((entries 4).drop 5).take 5) = true := by decide +kernel
private theorem part₃ : batch (((entries 4).drop 10).take 5) = true := by decide +kernel
private theorem part₄ : batch ((entries 4).drop 15) = true := by decide +kernel

private theorem batch_append {l m} (h : batch l = true) (g : batch m = true) :
    batch (l++m) = true := by
  simp only [batch, matchAll, List.all_append, Bool.and_eq_true]
  exact ⟨h, g⟩

private theorem distinct : search ![0, 1, 2, 3, 4] = true :=
  batch_append (batch_append part₁ part₂) (batch_append part₃ part₄)

private theorem short₁ : small 1 1 0 = true := by decide +kernel
private theorem short₂ : small 2 3 0 = true := by decide +kernel
private theorem short₃ : small 2 1 2 = true := by decide +kernel

/-- Sorted positions of the r markers, with no unused active column. -/
structure Layout (r : ℕ) (p : Row → ℕ) : Prop where
  mono : Monotone p
  bound : ∀ i, p i ≤ 5
  active : ∀ i, p i < 5 ↔ i.val < r
  full : ∀ i k, k < p i → p i < 5 → ∃ j, p j = k

variable {r : ℕ} {p : Row → ℕ}

theorem Layout.first (l : Layout r p) (hr : 0 < r) : p 0 = 0 := by
  by_contra! h
  obtain ⟨j, hj⟩ := l.full 0 0 (Nat.pos_of_ne_zero h) ((l.active 0).mpr hr)
  exact h (Nat.eq_zero_of_le_zero ((l.mono (Fin.zero_le j)).trans_eq hj))

theorem Layout.step (l : Layout r p) {i j : Row} (hs : j.val = i.val+1)
    (hj : j.val < r) : p j ∈ next (p i) := by
  have hi := l.mono (show i ≤ j by rw [Fin.le_def, hs]; omega)
  simp only [next, List.mem_cons, List.not_mem_nil, or_false]
  by_contra! h
  obtain ⟨k, hk⟩ := l.full j (p i+1) (by omega) ((l.active j).mpr hj)
  rcases le_or_gt k i with e|e
  · have := l.mono e
    omega
  · have := l.mono (show j ≤ k by rw [Fin.le_def, hs]; exact e)
    omega

theorem Layout.absent (l : Layout r p) {i : Row} (hi : r ≤ i.val) : p i = 5 :=
  le_antisymm (l.bound _) (le_of_not_gt fun e => hi.not_gt ((l.active _).mp e))

theorem templates {M : Grid} {q} (h : Admissible r M q)
    (l : Layout r p) (hl : located M p) (hr : r = 1 ∨ r = 2 ∨ r = 5) :
    r = 2 ∧ mixed M = true := by
  have h₀ := l.first (by omega)
  have e := eta5 p
  rw [h₀] at e
  rcases hr with rfl|rfl|rfl
  · rw [l.absent (i := 1) (by decide), l.absent (i := 2) (by decide),
      l.absent (i := 3) (by decide), l.absent (i := 4) (by decide)] at e
    rw [← e] at hl
    exact short h hl (by decide) short₁
  · rw [l.absent (i := 2) (by decide), l.absent (i := 3) (by decide),
      l.absent (i := 4) (by decide)] at e
    have h₁ := l.step (i := 0) (j := 1) rfl (by decide)
    rw [h₀] at h₁
    simp [next] at h₁
    rcases h₁ with h₁ | h₁ <;> rw [h₁] at e <;> rw [← e] at hl
    · exact short h hl (by decide) short₂
    · exact short h hl (by decide) short₃
  · exfalso
    apply impossible h hl
    have h₁ := l.step (i := 0) (j := 1) rfl (by decide)
    rw [h₀] at h₁
    have h₂ := l.step (i := 1) (j := 2) rfl (by decide)
    have h₃ := l.step (i := 2) (j := 3) rfl (by decide)
    have h₄ := l.step (i := 3) (j := 4) rfl (by decide)
    have hp := repeated
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp _ h₁ _ h₂ _ h₃ _ h₄ with hd|hd
    · simp [next] at h₁ h₂ h₃ h₄
      rw [show p 1 = 1 by omega, show p 2 = 2 by omega, show p 3 = 3 by omega, hd] at e
      rw [← e]
      exact distinct
    · rwa [e] at hd

end Shannon.Lines.Mark
