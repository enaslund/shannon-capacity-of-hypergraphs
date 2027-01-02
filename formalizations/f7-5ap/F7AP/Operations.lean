module

public import F7AP.Capacity

/-!
# Substitution, powers and separated pieces

The inner test in a substitution need only hold when the five outer
letters are equal. In a separated union we can choose any word of
piece labels before filling the two sets of positions independently.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Model
open Filter Topology

variable {α β γ : Type} (X : Model α) (Y : Model β) (Z : Model γ)

/-- Read a letter by a map to another alphabet. -/
def pull (f : β → α) : Model β where
  edge x := X.edge (fun i => f (x i))
  diag a := X.diag (f a)

def discrete (α : Type) : Model α where
  edge := Same
  diag _ _ := rfl

def prod : Model (α × β) where
  edge x := X.edge (fun i => (x i).1) ∧ Y.edge (fun i => (x i).2)
  diag x := ⟨X.diag x.1, Y.diag x.2⟩

def power (m : ℕ) : Model (Fin m → α) where
  edge x := ∀ t, X.edge (fun i => x i t)
  diag x t := X.diag (x t)

variable [Fintype α] [Fintype β] [Fintype γ]

omit [Fintype α] in
theorem map_le (f : α → β) (h : ∀ x, Y.edge (fun i => f (x i)) → X.edge x) :
    X.val ≤ Y.val := by
  apply X.val_le Y.nonneg
  intro n hn C
  let D : Code Y n := ⟨C.Idx, fun a j => f (C.word a j),
    fun t e => C.valid t (fun j => h _ (e j))⟩
  exact D.size_le hn

omit [Fintype β] in
theorem pull_le (f : β → α) : (X.pull f).val ≤ X.val :=
  map_le _ _ f fun _ h => h

theorem discrete_le (h : ∀ x, X.edge x → Same x) : Fintype.card α ≤ X.val := by
  let C : Code X 1 := ⟨α, fun a _ => a, fun t e => h t (e 0)⟩
  simpa only [pow_one, Code.size, C] using C.size_le (by decide)

/-- Flatten a length-n code on m-tuples, or regroup m codes of length n. -/
theorem power_val (m : ℕ) (hm : 0 < m) : (X.power m).val = X.val ^ m := by
  apply le_antisymm
  · apply val_le _ (pow_nonneg X.nonneg _)
    intro n hn C
    let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
    let w (a : C.Idx) (i : Fin (n*m)) := C.word a (e.symm i).1 (e.symm i).2
    have h : IsCode X.edge w := by
      intro t ht
      apply C.valid t
      intro j s
      simpa only [w, Equiv.symm_apply_apply] using ht (e (j, s))
    rw [← pow_mul, mul_comm]
    exact (show Code X (n*m) from ⟨_, w, h⟩).size_le (Nat.mul_pos hn hm)
  · let y := (X.power m).val ^ (m⁻¹ : ℝ)
    have h : X.val ≤ y := by
      apply X.val_le (Real.rpow_nonneg (X.power m).nonneg _)
      intro n hn C
      let D : Code (X.power m) n :=
        ⟨Fin m → C.Idx, fun a j i => C.word (a i) j,
          fun t e i => funext fun k => C.valid (fun l => t l k) (fun j => e j k) i⟩
      apply le_of_pow_le_pow_left₀ hm.ne' (pow_nonneg (Real.rpow_nonneg (X.power m).nonneg _) _)
      rw [← pow_mul, mul_comm, pow_mul, Real.rpow_inv_natCast_pow (X.power m).nonneg hm.ne']
      simpa only [Code.size, D, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using D.size_le hn
    exact (pow_le_pow_left₀ X.nonneg h m).trans_eq
      (Real.rpow_inv_natCast_pow (X.power m).nonneg hm.ne')

omit [Fintype α] [Fintype β] [Fintype γ] in
private theorem lower₂ {f : ℝ → ℝ → ℝ}
    (hx : 0 < X.val) (hy : 0 < Y.val)
    (cont : Continuous (fun t : ℝ => f (t * X.val) (t * Y.val)))
    (near : ∀ a b, 0 < a → a < X.val → 0 < b → b < Y.val → f a b ≤ Z.val) :
    f X.val Y.val ≤ Z.val := by
  have hl := cont.tendsto' 1 (f X.val Y.val) (by simp)
  apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) hl)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with t ht hp
  exact near _ _ (mul_pos hp hx) (mul_lt_of_lt_one_left hx ht)
    (mul_pos hp hy) (mul_lt_of_lt_one_left hy ht)

/-- Lift an outer code, then an inner code at fixed outer letters. -/
theorem substitute (f : α → β → γ)
    (outer : ∀ (a : Row α) (b : Row β), Z.edge (fun i => f (a i) (b i)) → X.edge a)
    (inner : ∀ a (b : Row β), Z.edge (fun i => f a (b i)) → Y.edge b) :
    X.val * Y.val ≤ Z.val := by
  rcases X.nonneg.eq_or_lt with hx|hx
  · simpa [← hx] using Z.nonneg
  rcases Y.nonneg.eq_or_lt with hy|hy
  · simpa [← hy] using Z.nonneg
  apply lower₂ X Y Z (f := (· * ·)) hx hy (by fun_prop)
  intro a b ha ha' hb hb'
  obtain ⟨c, hc, H⟩ := X.approximate ha ha'
  choose C hC using H
  obtain ⟨d, hd, H⟩ := Y.approximate hb hb'
  choose D hD using H
  apply exp_le (mul_pos hc hd) Z.nonneg 0 (C := 1)
  intro n hn
  let w (s : (C n).Idx × (D n).Idx) (j : Fin n) :=
    f ((C n).word s.1 j) ((D n).word s.2 j)
  have hw : IsCode Z.edge w := by
    intro t e i
    have h := (C n).valid (fun r => (t r).1) (fun j => outer _ _ (e j))
    refine Prod.ext (h i) ((D n).valid (fun r => (t r).2)
      (fun j => inner ((C n).word (t 0).1 j) _ ?_) i)
    simpa only [w, h] using e j
  let T : Code Z n := ⟨_, w, hw⟩
  rw [pow_zero, one_mul, one_mul, mul_pow, mul_mul_mul_comm]
  refine (mul_le_mul (hC n) (hD n) (by positivity) (C n).nonneg).trans ?_
  simpa only [Code.size, T, Fintype.card_prod, Nat.cast_mul] using T.size_le hn

theorem prod_le : X.val * Y.val ≤ (X.prod Y).val :=
  substitute X Y _ Prod.mk (fun _ _ h => h.1) (fun _ _ h => h.2)

private theorem same_fiber {ι : Type} {D : ι → Type} (f : Row (Σ i, D i))
    (h : ∀ i, (f i).1 = (f 0).1) :
    ∃ (s : ι) (g : Row (D s)), f = fun i => ⟨s, g i⟩ := by
  have hx (i) : ∃ b : D (f 0).1, f i = ⟨(f 0).1, b⟩ := by
    rw [← h i]
    exact ⟨(f i).2, rfl⟩
  choose g hg using hx
  exact ⟨_, g, funext hg⟩

/-- A binary partition that no edge crosses adds the two capacities. -/
theorem separated (l : α → γ) (r : β → γ) (tag : γ → Bool)
    (hl : ∀ a, tag (l a) = true) (hr : ∀ b, tag (r b) = false)
    (sep : ∀ t, Z.edge t → Same (fun i => tag (t i)))
    (left : ∀ t : Row α, Z.edge (fun i => l (t i)) → X.edge t)
    (right : ∀ t : Row β, Z.edge (fun i => r (t i)) → Y.edge t) :
    X.val + Y.val ≤ Z.val := by
  rcases X.nonneg.eq_or_lt with hx|hx
  · rw [← hx, zero_add]; exact map_le Y Z r right
  rcases Y.nonneg.eq_or_lt with hy|hy
  · rw [← hy, add_zero]; exact map_le X Z l left
  apply lower₂ X Y Z (f := (· + ·)) hx hy (by fun_prop)
  intro a b ha ha' hb hb'
  obtain ⟨c, hc, H⟩ := X.approximate ha ha'
  choose C hC using H
  obtain ⟨d, hd, H⟩ := Y.approximate hb hb'
  choose D hD using H
  apply exp_le (mul_pos hc hd) Z.nonneg 0 (C := 1)
  intro n hn
  let F := Finset (Fin n)
  let A (s : F) := C (Fintype.card {j // j ∈ s})
  let B (s : F) := D (Fintype.card {j // j ∉ s})
  let I (s : F) := (A s).Idx × (B s).Idx
  let w (x : Σ s, I s) (j : Fin n) :=
    if h : j ∈ x.1 then l ((A x.1).word x.2.1 (Fintype.equivFin _ ⟨j, h⟩))
    else r ((B x.1).word x.2.2 (Fintype.equivFin _ ⟨j, h⟩))
  have wt (x j) : tag (w x j) = true ↔ j ∈ x.1 := by
    unfold w
    split <;> simp [*]
  have hw : IsCode Z.edge w := by
    intro t e
    have ht (i) : (t i).1 = (t 0).1 := by
      ext j
      rw [← wt, ← wt]
      exact iff_of_eq (congrArg (fun b => b = true) (sep _ (e j) i))
    obtain ⟨s, g, rfl⟩ := same_fiber t ht
    intro i
    apply congrArg (Sigma.mk s)
    apply Prod.ext
    · apply (A s).valid (fun q => (g q).1) _ i
      intro j
      obtain ⟨⟨k, hk⟩, rfl⟩ := (Fintype.equivFin {j // j ∈ s}).surjective j
      exact left _ (by simpa only [w, dite_eq_left hk] using e k)
    · apply (B s).valid (fun q => (g q).2) _ i
      intro j
      obtain ⟨⟨k, hk⟩, rfl⟩ := (Fintype.equivFin {j // j ∉ s}).surjective j
      exact right _ (by simpa only [w, dite_eq_right hk] using e k)
  let T : Code Z n := ⟨_, w, hw⟩
  rw [pow_zero, one_mul, one_mul]
  refine le_trans ?_ (T.size_le hn)
  have hsum : (a+b)^n = ∑ s : F, a ^ Fintype.card {j // j ∈ s} *
      b ^ Fintype.card {j // j ∉ s} := by
    simpa [F, Fintype.card_subtype_compl, Fintype.card_coe] using
      (Finset.sum_pow_mul_eq_add_pow a b (Finset.univ : Finset (Fin n))).symm
  change _ ≤ (Fintype.card (Σ s, I s) : ℝ)
  rw [hsum, Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [mul_mul_mul_comm]
  simpa only [I, A, B, Fintype.card_prod, Nat.cast_mul, Code.size] using
    mul_le_mul (hC (Fintype.card {j // j ∈ s})) (hD (Fintype.card {j // j ∉ s}))
      (by positivity) (A s).nonneg

end Shannon.Five.Model
