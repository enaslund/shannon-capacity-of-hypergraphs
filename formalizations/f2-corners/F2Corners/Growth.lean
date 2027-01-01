module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Subadditive
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Growth of corner-free sets

We use three axes with fixed roles. The first compares words 1 and 2,
the second compares words 1 and 3 and the third compares words 2 and 3.
Concatenation adds lengths. Fekete's lemma then gives the growth rate.
-/

@[expose] public section
noncomputable section
namespace F2Corners

open Filter Topology Real

/-- The largest cardinality of a corner-free set in 𝔽₂ⁿ × 𝔽₂ⁿ. -/
def maxSize (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)), IsCornerFree S ∧ S.ncard = k}

abbrev Bit := ZMod 2
abbrev Bits (K : Type) := K → Bit

/-- Equality on the three pairs of roles. -/
def Agree {I A B C : Type} (x : I → A) (y : I → B) (z : I → C) (i j k : I) : Prop :=
  x i = x j ∧ y i = y k ∧ z j = z k

/-- A block of binary coordinates, with axes x, y and x + y. -/
structure Block (I : Type) where
  K : Type
  [finite : Fintype K]
  x : I → Bits K
  y : I → Bits K
  z : I → Bits K
  sum : ∀ i, x i + y i = z i

attribute [instance] Block.finite

namespace Block
variable {I J : Type}

/-- Number of physical coordinates. -/
def len (P : Block I) := Fintype.card P.K

/-- The three indexed words form a possibly trivial corner. -/
def test (P : Block I) := Agree P.x P.y P.z

def pull (P : Block I) (f : J → I) : Block J where
  K := P.K
  x := P.x ∘ f
  y := P.y ∘ f
  z := P.z ∘ f
  sum i := P.sum (f i)

def join (P Q : Block I) : Block I where
  K := P.K ⊕ Q.K
  x i := Sum.elim (P.x i) (Q.x i)
  y i := Sum.elim (P.y i) (Q.y i)
  z i := Sum.elim (P.z i) (Q.z i)
  sum i := by
    funext s
    cases s with
    | inl s => exact congrFun (P.sum i) s
    | inr s => exact congrFun (Q.sum i) s

@[simp] lemma len_join (P Q : Block I) : (P.join Q).len = P.len + Q.len :=
  Fintype.card_sum

@[simp] lemma len_pull (P : Block I) (f : J → I) : (P.pull f).len = P.len := rfl

lemma test_join {P Q : Block I} {i j k} (h : (P.join Q).test i j k) :
    P.test i j k ∧ Q.test i j k :=
  ⟨⟨funext fun s => congrFun h.1 (.inl s), funext fun s => congrFun h.2.1 (.inl s),
    funext fun s => congrFun h.2.2 (.inl s)⟩,
   ⟨funext fun s => congrFun h.1 (.inr s), funext fun s => congrFun h.2.1 (.inr s),
    funext fun s => congrFun h.2.2 (.inr s)⟩⟩

end Block

private def sizes (n : ℕ) :=
  {k | ∃ S : Set (Bits (Fin n) × Bits (Fin n)), IsCornerFree S ∧ S.ncard = k}

private lemma one_mem (n : ℕ) : 1 ∈ sizes n :=
  ⟨{0}, isCornerFree_singleton _, Set.ncard_singleton _⟩

private lemma bounded (n : ℕ) : 4 ^ n ∈ upperBounds (sizes n) := by
  rintro k ⟨S, _, rfl⟩
  have h := Set.ncard_le_ncard (Set.subset_univ S)
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Bits,
    Fintype.card_fun, Bit, ZMod.card, ← mul_pow] using h

lemma maxSize_pos (n : ℕ) : 0 < maxSize n :=
  le_csSup (s := sizes n) ⟨_, bounded n⟩ (one_mem n)

lemma attained (n : ℕ) :
    ∃ S : Set (Bits (Fin n) × Bits (Fin n)), IsCornerFree S ∧ S.ncard = maxSize n :=
  Nat.sSup_mem (s := sizes n) ⟨1, one_mem n⟩ ⟨_, bounded n⟩

/-- A block in which only equal indices pass gives an actual corner-free set. -/
lemma Block.bound {I : Type} [Fintype I] (P : Block I)
    (indep : ∀ i j k, P.test i j k → i = j ∧ i = k) :
    Fintype.card I ≤ maxSize P.len := by
  let e := (Fintype.equivFin P.K).symm
  let f (i : I) := (P.x i ∘ e, P.y i ∘ e)
  have inj : Function.Injective f := by
    intro i j h
    have hx : P.x i = P.x j := e.surjective.injective_comp_right (congrArg Prod.fst h)
    have hy : P.y i = P.y j := e.surjective.injective_comp_right (congrArg Prod.snd h)
    exact (indep i j j ⟨hx, hy, rfl⟩).1
  refine le_csSup (s := sizes P.len) ⟨_, bounded _⟩
    ⟨Set.range f, ?_, (Set.ncard_range_of_injective inj).trans Nat.card_eq_fintype_card⟩
  rintro a b c d ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, had⟩
  obtain ⟨hi, hi'⟩ := Prod.mk.inj hi
  obtain ⟨hj, hj'⟩ := Prod.mk.inj hj
  obtain ⟨hk, hk'⟩ := Prod.mk.inj hk
  have eq : P.z j = P.z k := by
    rw [← P.sum, ← P.sum]
    apply e.surjective.injective_comp_right
    change P.x j ∘ e + P.y j ∘ e = P.x k ∘ e + P.y k ∘ e
    rw [hj, hj', hk, hk']
    exact had
  have h := indep i j k ⟨e.surjective.injective_comp_right (hi.trans hj.symm),
    e.surjective.injective_comp_right (hi'.trans hk'.symm), eq⟩
  rw [← hi, ← hk, h.2]

private lemma optimal (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (P : Block I), P.len = n ∧ Fintype.card I = maxSize n ∧
      ∀ i j k, P.test i j k → i = j ∧ i = k := by
  classical
  obtain ⟨S, hs, hc⟩ := attained n
  let P : Block S := ⟨Fin n, fun i => i.1.1, fun i => i.1.2, fun i => i.1.1 + i.1.2,
    fun _ => rfl⟩
  refine ⟨S, inferInstance, P, Fintype.card_fin _, ?_, ?_⟩
  · rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hc
  rintro ⟨⟨a, b⟩, hi⟩ ⟨⟨c, d⟩, hj⟩ ⟨⟨e, f⟩, hk⟩ ⟨h, h', h''⟩
  change a = c at h
  change b = f at h'
  change c + d = e + f at h''
  subst c f
  have he := hs ⟨hi, hj, hk, h''⟩
  subst e
  have := add_left_cancel h''
  subst d
  exact ⟨rfl, rfl⟩

lemma maxSize_mul (m n : ℕ) : maxSize m * maxSize n ≤ maxSize (m + n) := by
  obtain ⟨I, fi, P, hp, hI, pi⟩ := optimal m
  obtain ⟨J, fj, Q, hq, hJ, qi⟩ := optimal n
  have h := ((P.pull (Prod.fst : I × J → I)).join (Q.pull Prod.snd)).bound (by
    intro i j k ht
    obtain ⟨a, b⟩ := Block.test_join ht
    obtain ⟨a₁, a₂⟩ := pi i.1 j.1 k.1 a
    obtain ⟨b₁, b₂⟩ := qi i.2 j.2 k.2 b
    exact ⟨Prod.ext a₁ b₁, Prod.ext a₂ b₂⟩)
  simpa only [Fintype.card_prod, hI, hJ, Block.len_join, Block.len_pull, hp, hq] using h

lemma fekete : Subadditive (fun n => -log (maxSize n)) := by
  intro m n
  have h := log_le_log (by exact_mod_cast Nat.mul_pos (maxSize_pos m) (maxSize_pos n) :
    (0 : ℝ) < ↑(maxSize m * maxSize n)) (Nat.cast_le.mpr (maxSize_mul m n))
  rw [Nat.cast_mul, log_mul (by exact_mod_cast (maxSize_pos m).ne')
    (by exact_mod_cast (maxSize_pos n).ne')] at h
  exact (neg_le_neg h).trans_eq (neg_add _ _)

private lemma fekete_bdd :
    BddBelow (Set.range fun n : ℕ => -log (maxSize n) / n) := by
  refine ⟨-log 4, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := log_le_log (by exact_mod_cast maxSize_pos n : (0 : ℝ) < maxSize n)
    (Nat.cast_le.mpr (show maxSize n ≤ 4 ^ n from
      csSup_le (s := sizes n) ⟨1, one_mem n⟩ (bounded n)))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h
  by_cases hn : n = 0
  · simp [hn, log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
  linarith

/-- Natural logarithm of the growth constant. -/
def rate : ℝ := -fekete.lim

lemma maxSize_log (n : ℕ) : log (maxSize n) ≤ n * rate := by
  by_cases hn : n = 0
  · have h : maxSize n ≤ 4 ^ n :=
      csSup_le (s := sizes n) ⟨1, one_mem n⟩ (bounded n)
    rw [hn, pow_zero] at h
    rw [hn, le_antisymm h (maxSize_pos 0)]
    simp
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp (fekete.lim_le_div fekete_bdd hn)
  unfold rate
  linarith

/-- The n-th roots of the maximum cardinalities converge. -/
theorem growth :
    Tendsto (fun n : ℕ => (maxSize n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (exp rate)) := by
  apply (fekete.tendsto_lim fekete_bdd).neg.rexp.congr'
  exact Eventually.of_forall fun n => by
    simp [rpow_def_of_pos (by exact_mod_cast maxSize_pos n : (0 : ℝ) < maxSize n),
      div_eq_mul_inv]

/-- Strict bounds on the limit give sets in every sufficiently large dimension. -/
theorem large {b : ℝ} (hb : 0 < b) (h : b < exp rate) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (Bits (Fin n) × Bits (Fin n)),
      IsCornerFree S ∧ b ^ n < S.ncard := by
  filter_upwards [growth.eventually (lt_mem_nhds h), eventually_gt_atTop 0] with n hn hn'
  obtain ⟨S, hs, he⟩ := attained n
  refine ⟨S, hs, ?_⟩
  rw [he]
  have hh := pow_lt_pow_left₀ hn hb.le hn'.ne'
  rwa [Real.rpow_inv_natCast_pow (by positivity) hn'.ne'] at hh

end F2Corners
