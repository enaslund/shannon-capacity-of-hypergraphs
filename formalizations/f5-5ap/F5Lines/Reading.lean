module

public import F5Lines.Scan

/-!
# Consequences for a full block

All inactive columns are constant, so they contribute the same amount
to every rank and checksum. Exchange and precedence tests on active
columns are therefore necessary conditions on the original reading.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Finset

variable {Ω : Type} [Fintype Ω] [LinearOrder Ω]
variable {x : Row → Ω → F} {b : Row → Bool} {q : Ω → ZMod 11}

theorem Reading.same (R : Reading x b q) (h : Flat x) : Flat b := by
  intro i j
  rw [Bool.eq_iff_iff, R.marked, R.marked, h i j]

theorem Reading.ordinary (R : Reading x b q) (h : ∀ i, b i = false) : Flat x := by
  intro i j
  funext a
  apply plain_column (R.valid a) _ i j
  intro t
  exact Bool.eq_false_iff.mpr fun ht => (Bool.eq_false_iff.mp (h t)) ((R.marked t).mpr ⟨a, ht⟩)

private theorem Reading.no_full (R : Reading x b q) (h : ¬Flat x)
    (a : Ω) (i) (hi : flag (x i a) = true) : ¬Flat (fun t => x t a) := by
  intro h'
  have hx (j) : flag (x j a) = true := (congrArg flag (h' j i)).trans hi
  apply h
  intro t u
  funext c
  by_cases he : a = c
  · exact he ▸ h' t u
  · exact plain_column (R.valid c)
      (fun j => Bool.eq_false_iff.mpr fun hj => he (R.unique j a c (hx j) hj)) t u

private theorem rank_bit {a b s : ℕ} (ha : (a+s) % 12 = 2) (h : a ≤ 20) :
    bit (b+24-a) = bit (b+s+10) := by
  have : (b+24-a) % 12 = (b+s+10) % 12 := by omega
  simp only [bit, this]

private theorem score_le (M : Grid) (i) : score M i ≤ 20 := by
  apply le_trans (sum_le_sum (s := univ) fun j _ => rank_le (M j i))
  simp

/-- A nonconstant reading with one, two or five marked rows has exactly
two. Among the other three rows both shades occur. -/
theorem Reading.pattern (R : Reading x b q) (h : ¬Flat x)
    (hr : ones b = 1 ∨ ones b = 2 ∨ ones b = 5) :
    ones b = 2 ∧ ∃ i j, b i = false ∧ b j = false ∧
      bit (totalRank (x i) + 10) ≠ bit (totalRank (x j) + 10) := by
  classical
  let s : Finset Ω := univ.filter (fun a => ∃ i, flag (x i a) = true)
  have hs (a) : a ∈ s ↔ ∃ i, flag (x i a) = true := by simp [s]
  have hk : s.card ≤ 5 := by
    choose f hf using fun a : s => (hs _).mp a.property
    have hi : Function.Injective f := by
      intro i j h
      exact Subtype.ext (R.unique (f i) _ _ (hf i) (by rw [h]; exact hf j))
    simpa using Fintype.card_le_of_injective f hi
  let e := s.orderIsoOfFin rfl
  let addr := fun j : Fin s.card => (e j).val
  have ha : StrictMono addr := fun _ _ h => e.strictMono h
  have inside (a) (h : a ∈ s) : ∃ j, addr j = a :=
    ⟨e.symm ⟨a, h⟩, by simp [addr]⟩
  have outside (a) (h : a ∉ s) : Flat (fun t => x t a) :=
    plain_column (R.valid a) fun i => Bool.eq_false_iff.mpr fun hi => h ((hs _).mpr ⟨i, hi⟩)
  let M : Grid := fun j => if hj : j.val < s.card then fun i => x i (addr ⟨j.val, hj⟩)
    else fun _ => 0
  let Q (j : Row) : ZMod 11 := if hj : j.val < s.card then q (addr ⟨j.val, hj⟩) else 0
  have m (j : Row) (hj : j.val < s.card) (i) : M j i = x i (addr ⟨j.val, hj⟩) := by
    simp [M, hj]
  have blank (j : Row) (hj : s.card ≤ j.val) : M j = fun _ => 0 :=
    dite_eq_right (not_lt.mpr hj)
  have live (j : Row) (i) (hj : undo (M j i) ≠ 0) : j.val < s.card := by
    by_contra! he
    rw [blank j he] at hj
    exact hj rfl
  have flagLive (j : Row) (i) (hj : flag (M j i) = true) : j.val < s.card :=
    live _ _ ((show ∀ z : F, flag z = true → undo z ≠ 0 by decide +kernel) _ hj)
  have S : Scan M b s.card := by
    refine ⟨fun j => ?_, blank, ?_, ?_, ?_⟩
    · unfold M
      split
      · exact R.valid _
      · exact coarse_diag _
    · intro j hj
      obtain ⟨i, hi⟩ := (hs _).mp (e ⟨j.val, hj⟩).property
      simp only [M, dite_eq_left hj]
      exact ⟨R.no_full h _ i hi, i, hi⟩
    · intro i
      rw [R.marked]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨j, rfl⟩ := inside a ((hs _).mpr ⟨i, ha⟩)
        exact ⟨Fin.castLE hk j, by rw [m _ j.isLt]; exact ha⟩
      · rintro ⟨j, hj⟩
        rw [m j (flagLive _ _ hj)] at hj
        exact ⟨_, hj⟩
    · intro i a c ht hu
      rw [m a (flagLive _ _ ht)] at ht
      rw [m c (flagLive _ _ hu)] at hu
      exact Fin.ext (congrArg (@Fin.val s.card) (ha.injective (R.unique _ _ _ ht hu)))
  obtain ⟨σ, p, hp, hl, hb⟩ := S.arrange
  let N : Grid := fun j => M j ∘ σ
  have sum_eq {A : Type} [AddCommMonoid A] (g : F → ZMod 11 → A) (hg : g 0 0 = 0)
      (i : Row) :
      ∑ a, g (x (σ i) a) (q a) =
        (∑ j, g (N j i) (Q j)) + ∑ a ∈ sᶜ, g (x 0 a) (q a) := by
    rw [← sum_add_sum_compl s]
    congr 1
    · rw [s.sum_subtype (fun _ => Iff.rfl), ← Equiv.sum_comp e.toEquiv]
      apply Fintype.sum_of_injective (Fin.castLE hk) (Fin.castLE_injective hk)
      · intro j hj
        have hj' : s.card ≤ j.val := le_of_not_gt fun hd => hj ⟨⟨_, hd⟩, rfl⟩
        simp [N, M, Q, not_lt.mpr hj', hg]
      · intro j
        simp [N, M, Q, j.isLt, addr]
    · exact sum_congr rfl fun a h => congrArg (fun z => g z (q a))
        (outside a (mem_compl.mp h) (σ i) 0)
  let s₀ := ∑ a ∈ sᶜ, rank (x 0 a)
  have hrank (i) : totalRank (x (σ i)) = score N i + s₀ :=
    sum_eq (fun z _ => rank z) rfl i
  have h₀ : b (σ 0) = true := (hb 0).mpr (show 0 < ones b by omega)
  have hr₀ := R.ranks _ h₀
  rw [hrank] at hr₀
  have H : Admissible (ones b) N Q := by
    constructor
    · intro i hi
      have h' := R.ranks _ ((hb i).mpr hi)
      rw [hrank] at h'
      omega
    · intro i hi
      have ht := R.checks _ _ ((hb i).mpr hi) h₀
      unfold checksum at ht
      have add := sum_eq (fun z u => sign z * u) (mul_zero _)
      exact add_right_cancel ((add i).symm.trans (ht.trans (add 0)))
    · intro i j hi hj he
      apply R.plain _ _ ((hb i).mpr hi)
        (Bool.eq_false_iff.mpr (fun e => hj.not_gt ((hb j).mp e)))
      intro a
      by_cases h : a ∈ s
      · obtain ⟨k, rfl⟩ := inside a h
        simpa [N, M, k.isLt] using he (Fin.castLE hk k)
      · exact congrArg undo (outside _ h (σ i) (σ j))
    · intro i d a hf had hn he
      have hd := flagLive d (σ i) hf
      have h₁ := live a (σ i) hn
      simp only [N, Function.comp_apply, m _ hd, m _ h₁] at hf hn ⊢
      simp only [Q, dite_eq_left hd, dite_eq_left h₁] at he ⊢
      obtain ⟨heq, hk⟩ := R.order _ _ _ hf (ha had) hn he
      refine ⟨heq, fun k hka hkd hv => ?_⟩
      have h₂ := live k (σ i) (by rw [hv, ← heq]; exact hn)
      rw [m k h₂] at hv
      rw [dite_eq_left h₂]
      exact hk _ (fun e => hka (Fin.ext (congrArg (@Fin.val s.card) (ha.injective e))))
        (fun e => hkd (Fin.ext (congrArg (@Fin.val s.card) (ha.injective e)))) hv
  obtain ⟨ht, hc⟩ := templates H hp hl hr
  have dark (i) : shade N i = bit (totalRank (x (σ i)) + 10) := by
    rw [hrank]
    exact rank_bit hr₀ (score_le _ _)
  have off (i : Row) (hi : 2 ≤ i.val) : b (σ i) = false :=
    Bool.eq_false_iff.mpr fun e => hi.not_gt (ht ▸ (hb i).mp e)
  simp only [mixed, Bool.or_eq_true, bne_iff_ne, dark] at hc
  refine ⟨ht, ?_⟩
  rcases hc with h|h
  · exact ⟨_, _, off 2 (by decide), off 3 (by decide), h⟩
  · exact ⟨_, _, off 2 (by decide), off 4 (by decide), h⟩

end Shannon.Lines.Mark
