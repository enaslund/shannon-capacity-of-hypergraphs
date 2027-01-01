module

public import Shannon.Codes
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Separating three lists with one linear map

A candidate has three words of integer labels with coordinatewise sum zero.
For each word, specify a list of at most M alternatives. One can forbid
collisions with all three lists while fixing the three hash values at a
loss of only O(M²). The implied constant depends only on the label range.
-/

namespace Shannon.TernaryCorner
open Finset

variable {D κ ι : Type} [Fintype κ] [Fintype ι]

/-- A common linear functional, applied to a word of labels. -/
def lin {p : ℕ} (v : D → ℤ) (a : κ → ZMod p) (x : κ → D) : ZMod p :=
  ∑ i, a i * (v (x i) : ZMod p)

section
variable {p : ℕ} [Fact p.Prime] [DecidableEq κ]

private theorem collision (v : D → ℤ)
    (hv : Function.Injective fun x => (v x : ZMod p))
    {x y : κ → D} (hxy : x ≠ y) :
    #{a : κ → ZMod p | lin v a x = lin v a y} * p ≤
      Fintype.card (κ → ZMod p) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  let S : Finset (κ → ZMod p) := {a : κ → ZMod p | lin v a x = lin v a y}
  let bump (a : κ → ZMod p) (t : ZMod p) (j : κ) := a j + if j = i then t else 0
  have shift (a : κ → ZMod p) (t : ZMod p) (z : κ → D) :
      lin v (bump a t) z = lin v a z + t * (v (z i) : ZMod p) := by
    simp [bump, lin, add_mul, sum_add_distrib, ite_mul]
  let f : S × ZMod p → κ → ZMod p := fun b => bump b.1.val b.2
  have inj : Function.Injective f := by
    rintro ⟨⟨a,ha⟩,s⟩ ⟨⟨b,hb⟩,t⟩ he
    change bump a s = bump b t at he
    have hx := congrArg (fun c => lin v c x) he
    have hy := congrArg (fun c => lin v c y) he
    have ha' : lin v a x = lin v a y := (mem_filter.mp ha).2
    have hb' : lin v b x = lin v b y := (mem_filter.mp hb).2
    simp only [shift, ha', hb'] at hx hy
    have hst : s = t := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (show (v (x i) : ZMod p) ≠ (v (y i) : ZMod p)
        from fun h => hi (hv h)))
      rw [mul_sub, mul_sub]
      simpa only [add_sub_add_left_eq_sub] using congrArg₂ (· - ·) hx hy
    subst t
    exact Prod.ext (Subtype.ext (funext fun j => add_right_cancel (congrFun he j))) rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card, S] using
    Fintype.card_le_of_injective f inj

private theorem many_good (v : D → ℤ)
    (hv : Function.Injective fun x => (v x : ZMod p))
    (x : ι → Fin 3 → κ → D) (alt : ι → Fin 3 → Finset (κ → D))
    {M : ℕ} (hM : ∀ i j, #(alt i j) ≤ M) (hp : 6 * M ≤ p)
    (hne : ∀ i j y, y ∈ alt i j → x i j ≠ y) :
    ∃ (a : κ → ZMod p) (S : Finset ι), Fintype.card ι ≤ 2 * #S ∧
      ∀ i ∈ S, ∀ j y, y ∈ alt i j → lin v a (x i j) ≠ lin v a y := by
  classical
  let A := Fintype.card (κ → ZMod p)
  let bad (i : ι) (j : Fin 3) (y : κ → D) : Finset (κ → ZMod p) :=
    {a : κ → ZMod p | lin v a (x i j) = lin v a y}
  let lose (i : ι) := univ.biUnion fun j => (alt i j).biUnion (bad i j)
  have few (i : ι) : 2 * #(lose i) ≤ A := by
    have axis (j) : #((alt i j).biUnion (bad i j)) * p ≤ M * A := by
      calc
        _ ≤ (∑ y ∈ alt i j, #(bad i j y)) * p :=
          Nat.mul_le_mul_right _ card_biUnion_le
        _ ≤ ∑ _ ∈ alt i j, A := by
          rw [sum_mul]
          exact sum_le_sum fun y hy => collision v hv (hne i j y hy)
        _ ≤ M * A := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hM i j)
    apply le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
    calc
      _ ≤ 2 * ((∑ j, #((alt i j).biUnion (bad i j))) * p) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card_biUnion_le)
      _ ≤ 2 * ∑ _ : Fin 3, M * A := by
        rw [sum_mul]
        exact Nat.mul_le_mul_left _ (sum_le_sum fun j _ => axis j)
      _ = 6 * M * A := by simp; ring
      _ ≤ A * p := by rw [mul_comm A]; exact Nat.mul_le_mul_right _ hp
  let del (a : κ → ZMod p) : Finset ι := {i | a ∈ lose i}
  have avg : ∑ a, 2 * #(del a) ≤ ∑ _ : κ → ZMod p, Fintype.card ι := by
    calc
      _ = ∑ i, 2 * #(lose i) := by
        simp only [del, card_filter, ← mul_sum]
        rw [sum_comm]
        simp
      _ ≤ ∑ _ : ι, A := sum_le_sum fun i _ => few i
      _ = _ := by simp [A, mul_comm]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty avg
  refine ⟨a, univ \ del a, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  · intro i hi j y hy h
    apply (mem_sdiff.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr
      ⟨y, hy, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩⟩

end

omit [Fintype ι] in
private theorem large_fiber {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (S : Finset ι) (g : ι → β) :
    ∃ b, #S ≤ Fintype.card β * #{i ∈ S | g i = b} := by
  have h : ∑ _ : β, #S ≤ ∑ b : β, Fintype.card β * #{i ∈ S | g i = b} := by
    rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
    simp
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨b,hb⟩

/-- The same hash is used on three axes. Fixing two images fixes the third.
Only M enters the exponential cost when applying this to products. -/
theorem separate (v : D → ℤ) (hv : Function.Injective v) {r : ℕ}
    (hr : ∀ x, -(r : ℤ) ≤ v x ∧ v x ≤ r)
    (x : ι → Fin 3 → κ → D)
    (hz : ∀ i k, v (x i 0 k) + v (x i 1 k) + v (x i 2 k) = 0)
    (alt : ι → Fin 3 → Finset (κ → D))
    {M : ℕ} (hpos : 0 < M) (hM : ∀ i j, #(alt i j) ≤ M)
    (hne : ∀ i j y, y ∈ alt i j → x i j ≠ y) :
    ∃ S : Finset ι, Fintype.card ι ≤ 2 * ((12 + 4 * r) * M) ^ 2 * #S ∧
      ∀ i ∈ S, ∀ l ∈ S, ∀ j, x l j ∉ alt i j := by
  classical
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (6*M+2*r) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have inj : Function.Injective fun z => (v z : ZMod p) := by
    let w (z : D) := (v z + r).toNat
    have eq (z) : (w z : ℤ) = v z + r := Int.toNat_of_nonneg (by have := hr z; omega)
    have lt (z) : w z < p := by have := eq z; have := hr z; omega
    intro z t e
    change (v z : ZMod p) = (v t : ZMod p) at e
    have ec : (w z : ZMod p) = (w t : ZMod p) := by
      rw [← Int.cast_natCast (w z), ← Int.cast_natCast (w t), eq, eq, Int.cast_add, Int.cast_add, e]
    have E := congrArg ZMod.val ec
    rw [ZMod.val_cast_of_lt (lt _), ZMod.val_cast_of_lt (lt _)] at E
    apply hv
    have := eq z
    have := eq t
    omega
  obtain ⟨a,S,hS,good⟩ := many_good v inj x alt hM (by omega) hne
  let g (i : ι) := (lin v a (x i 0), lin v a (x i 1))
  have sum (i) : lin v a (x i 0) + lin v a (x i 1) + lin v a (x i 2) = 0 := by
    unfold lin
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro k _
    rw [← mul_add, ← mul_add, ← Int.cast_add, ← Int.cast_add, hz, Int.cast_zero, mul_zero]
  obtain ⟨b,hb⟩ := large_fiber S g
  rw [Fintype.card_prod, ZMod.card, ← sq] at hb
  refine ⟨{i ∈ S | g i = b}, ?_, ?_⟩
  · have hp' : p ≤ (12 + 4 * r) * M := by nlinarith
    rw [mul_assoc]
    exact hS.trans (Nat.mul_le_mul_left _ (hb.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp' 2))))
  · intro i hi l hl j h
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    have he := hi''.trans (mem_filter.mp hl).2.symm
    apply good i hi' j _ h
    have h0 : lin v a (x i 0) = lin v a (x l 0) := congrArg Prod.fst he
    have h1 : lin v a (x i 1) = lin v a (x l 1) := congrArg Prod.snd he
    fin_cases j
    · exact h0
    · exact h1
    · have heq := (sum i).trans (sum l).symm
      rw [h0,h1] at heq
      exact add_left_cancel heq

end Shannon.TernaryCorner
