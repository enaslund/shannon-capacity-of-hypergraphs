module

public import Corners.Coding.Residues

/-! # The price of a single carry vanishes over many coprime moduli -/

@[expose] public section
noncomputable section
namespace Corners.Coding
open Finset Filter

def reduce {A : Type} (m : ℕ) (T : Axis → A → ℤ) :=
  fun l i => (T l i : ZMod m)

structure Trial (p m : ℕ) where
  A : Type
  [finite : Fintype A]
  T : Axis → A → ℤ
  sum : Balanced T
  inj : Function.Injective (triple T)
  w : Axis → A → ℝ
  v : Axis → A → ℝ
  first : ∀ l, Cost (reduce p T l) (reduce m T l) (w l)
  second : ∀ l, Cost (context (reduce p T) (reduce m T) l) (T l) (v l)
  g : A → ℝ
  cube : ∀ i, g i ^ 3 = (∏ l, w l i * v l i)^2

attribute [instance] Trial.finite

def Trial.value {p m : ℕ} (t : Trial p m) := ∑ i, t.g i

variable {p : ℕ} [NeZero p]

theorem product_bound {J : Type} [Fintype J] [Nonempty J] {m : J → ℕ}
    [∀ j, NeZero (m j)] (hc : Pairwise (Function.onFun Nat.Coprime m))
    (t : ∀ j, Trial p (m j)) : ∏ j, (t j).value ≤ 9 * theta p ^ Fintype.card J := by
  classical
  let I := ∀ j, (t j).A
  let Z (a : Axis) (i : I) (j : J) := (t j).T a (i j)
  let X (a : Axis) (i : I) (j : J) := (Z a i j : ZMod p)
  let Y (a : Axis) (i : I) (j : J) := (Z a i j : ZMod (m j))
  let w (a : Axis) (i : I) := ∏ j, (t j).w a (i j)
  let v (a : Axis) (i : I) := ∏ j, (t j).v a (i j)
  have hz : Balanced Z := fun i => funext fun j => (t j).sum (i j)
  have hx : Balanced X := by
    intro i
    funext j
    change (Z 0 i j : ZMod p) + Z 1 i j + Z 2 i j = 0
    rw [← Int.cast_add,← Int.cast_add,show Z 0 i j + Z 1 i j + Z 2 i j = 0 from congrFun (hz i) j,
      Int.cast_zero]
  have hy : Balanced Y := by
    intro i
    funext j
    change (Z 0 i j : ZMod (m j)) + Z 1 i j + Z 2 i j = 0
    rw [← Int.cast_add,← Int.cast_add,show Z 0 i j + Z 1 i j + Z 2 i j = 0 from congrFun (hz i) j,
      Int.cast_zero]
  have hi : Function.Injective (triple Z) := by
    intro i k he
    exact funext fun j => (t j).inj (funext fun a => congrFun (congrFun he a) j)
  obtain ⟨L,hL,hY,hw⟩ := encode hc hy
  have h₁ := hw X w (fun a => Cost.pi (fun j => (t j).first a))
  have h₂ (a) : Cost (context X L a) (Z a) (v a) := by
    have h := Cost.pi (fun j => (t j).second a)
    refine h.pre id ?_
    intro i k e
    exact funext fun j => Prod.ext (congrFun (congrArg Prod.fst e) j)
      (funext fun l => congrFun (hY i k l (congrFun (congrArg Prod.snd e) l)) j)
  let g := fun i : I => (∏ j, (t j).g (i j)) / 9
  have he (i : I) : g i ^ 3 = (∏ a, w a i / 3 * v a i)^2 := by
    unfold g
    rw [div_pow,← prod_pow]
    simp_rw [Trial.cube]
    rw [prod_pow,Finset.prod_comm]
    simp_rw [prod_mul_distrib,prod_div_distrib,w,v]
    rw [prod_const,card_univ,Fintype.card_fin]
    ring
  have h := weighted_bound hx hL hz hi h₁ h₂ he
  unfold g at h
  rw [← sum_div,← Fintype.prod_sum,div_le_iff₀' (by norm_num)] at h
  exact h

theorem of_trials {b : ℝ} (ht : ∀ᶠ m : ℕ in atTop,
    m.Prime → ∃ t : Trial p m, b ≤ t.value) : b ≤ theta p := by
  have hp := theta_pos p
  rcases le_or_gt b 0 with hn|hb
  · exact hn.trans hp.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  apply drop_polynomial hp 0 (C := 9)
  intro n hn
  let S := {m : ℕ | Nat.Prime m ∧ N ≤ m}
  have hS : S.Infinite := by
    intro he
    obtain ⟨B,hB⟩ := he.bddAbove
    obtain ⟨q,hq,ht⟩ := Nat.exists_infinite_primes (max (B+1) N)
    exact (not_le.mpr ((le_max_left _ _).trans hq)) (hB (show q ∈ S from
      ⟨ht,(le_max_right _ _).trans hq⟩))
  let m (i : Fin n) := ((hS.natEmbedding S) i).val
  have hm (i) : m i ∈ S := ((hS.natEmbedding S) i).property
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).1.ne_zero⟩
  have h (i) := hN (m i) (hm i).2 (hm i).1
  choose t he using h
  have hc : Pairwise (Function.onFun Nat.Coprime m) := fun i j hij =>
    (Nat.coprime_primes (hm i).1 (hm j).1).mpr fun e =>
      hij (Fin.ext ((hS.natEmbedding S).injective (Subtype.ext e)))
  have h' := (prod_le_prod₀ (fun _ _ => hb.le) (fun i _ => he i)).trans (product_bound hc t)
  simpa using h'

end Corners.Coding
