module

public import F5Lines.Templates

/-!
# Reducing a reading to active positions

Order the positions containing marks and pad their list with blank columns
up to length five. A permutation of the rows puts the marks in the order
used by the finite check.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Finset

theorem ones_perm (b : Row → Bool) (σ : Equiv.Perm Row) : ones (b ∘ σ) = ones b :=
  Equiv.sum_comp σ fun i => (b i).toNat

theorem coarse_perm {x : Column} (h : coarse x) (σ : Equiv.Perm Row) : coarse (x ∘ σ) := by
  have he : zeros (x ∘ σ) = zeros x := Equiv.sum_comp σ fun i => if x i = 0 then (1:ℕ) else 0
  exact ⟨(Equiv.sum_comp σ x).trans h.1, he.symm ▸ h.2⟩

theorem first_bits {b : Row → Bool} (hb : ∀ i j, i ≤ j → b j = true → b i = true) :
    ∀ i : Row, b i = true ↔ i.val < ones b := by
  suffices ∀ a b c d e : Bool, (b → a) → (c → b) → (d → c) → (e → d) →
      ∀ i : Row, ![a, b, c, d, e] i = true ↔ i.val < ones ![a, b, c, d, e] by
    simpa only [eta5] using this (b 0) (b 1) (b 2) (b 3) (b 4)
      (hb _ _ (by decide)) (hb _ _ (by decide)) (hb _ _ (by decide)) (hb _ _ (by decide))
  decide +kernel

/-- Each marked row has a unique marked position, and the first k
columns contain all the marks. -/
structure Scan (M : Grid) (b : Row → Bool) (k : ℕ) : Prop where
  valid : ∀ j, coarse (M j)
  blank : ∀ j : Row, k ≤ j.val → M j = fun _ => 0
  live : ∀ j : Row, j.val < k → ¬Flat (M j) ∧ ∃ i, flag (M j i) = true
  marked : ∀ i, b i = true ↔ ∃ j, flag (M j i) = true
  unique : ∀ i a c, flag (M a i) = true → flag (M c i) = true → a = c

theorem Scan.arrange {M : Grid} {b : Row → Bool} {k : ℕ} (S : Scan M b k) :
    ∃ (σ : Equiv.Perm Row) (p : Row → ℕ), Layout (ones b) p ∧
      located (fun j => M j ∘ σ) p ∧ (∀ i : Row, b (σ i) = true ↔ i.val < ones b) := by
  have pos (i) : ∃ n : ℕ, n ≤ 5 ∧ (n < 5 ↔ b i = true) ∧
      ∀ j : Row, (n = j.val ↔ flag (M j i) = true) := by
    by_cases h : b i = true
    · obtain ⟨a, ha⟩ := (S.marked i).mp h
      exact ⟨a.val, a.isLt.le, iff_of_true a.isLt h,
        fun j => ⟨fun e => Fin.ext e ▸ ha, fun e => congrArg Fin.val (S.unique i a j ha e)⟩⟩
    · refine ⟨5, le_rfl, iff_of_false (by decide) h, fun j =>
        iff_of_false (ne_of_gt j.isLt) (fun he => h ((S.marked i).mpr ⟨j, he⟩))⟩
  choose u hu hb hv using pos
  let σ := Tuple.sort u
  let p := u ∘ σ
  have hm : Monotone p := Tuple.monotone_sort u
  have ha : ∀ i : Row, b (σ i) = true ↔ i.val < ones b := by
    have ht : ∀ i j, i ≤ j → (b ∘ σ) j = true → (b ∘ σ) i = true :=
      fun i j e h => (hb _).mp ((hm e).trans_lt ((hb _).mpr h))
    rw [← ones_perm b σ]
    exact first_bits ht
  refine ⟨σ, p, ⟨hm, fun _ => hu _, fun i => (hb _).trans (ha _), ?_⟩, ?_, ha⟩
  · intro i j hj hi
    let a : Row := ⟨p i, hi⟩
    have hf : flag (M a (σ i)) = true := (hv _ a).mp rfl
    have hk : a.val < k := by
      by_contra! h
      rw [S.blank a h] at hf
      exact (by decide : flag 0 ≠ true) hf
    obtain ⟨l, hl⟩ := (S.live ⟨j, hj.trans hi⟩ (hj.trans hk)).2
    exact ⟨σ.symm l, by simpa [p] using (hv l _).mpr hl⟩
  · intro j
    have hs : (fun i => p i == j.val) = (fun i => flag ((M j ∘ σ) i)) :=
      funext fun i => Bool.eq_iff_iff.mpr (beq_iff_eq.trans (hv _ _))
    rw [slot, hs]
    by_cases h : j.val < k
    · rcases classify (coarse_perm (S.valid j) σ) with f|⟨_, hf⟩
      · apply ((S.live j h).1 _).elim
        intro a c
        simpa using f (σ.symm a) (σ.symm c)
      exact hf
    · change pack (M j ∘ σ) ∈ _
      rw [S.blank j (le_of_not_gt h)]
      exact List.mem_cons_self

variable {Ω : Type} [Fintype Ω] [LinearOrder Ω]

def totalRank (x : Ω → F) := ∑ a, rank (x a)

def checksum (q : Ω → ZMod 11) (x : Ω → F) := ∑ a, sign (x a) * q a

/-- Local conditions on the actual words, before restricting the columns. -/
structure Reading (x : Row → Ω → F) (b : Row → Bool) (q : Ω → ZMod 11) : Prop where
  valid : ∀ j, coarse (fun i => x i j)
  marked : ∀ i, b i = true ↔ ∃ j, flag (x i j) = true
  unique : ∀ i a c, flag (x i a) = true → flag (x i c) = true → a = c
  ranks : ∀ i, b i = true → totalRank (x i) % 12 = 2
  checks : ∀ i j, b i = true → b j = true → checksum q (x i) = checksum q (x j)
  plain : ∀ i j, b i = true → b j = false → (∀ a, undo (x i a) = undo (x j a)) → False
  order : ∀ i b a, flag (x i b) = true → a < b → undo (x i a) ≠ 0 → q a = q b →
    undo (x i a) = undo (x i b) ∧
      ∀ k, k ≠ a → k ≠ b → undo (x i k) = undo (x i b) → q b ≠ q k

end Shannon.Lines.Mark
