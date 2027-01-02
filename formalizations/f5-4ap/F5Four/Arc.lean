module

public import F5Four.Norm

/-!
# The eight columns over 𝔽₁₂₅

We only need a multiplication, its norm identity and some parity
checks. The first three sites use the points 0, 1 and ∞. For each
pair of sites a check vanishes there and has square norm everywhere
else. This detects every step supported on at most three sites and
controls the square classes on four.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset

abbrev Site := Fin 8
abbrev X := Fin 5 → K

/-- Multiplication modulo T³ + T + 1. -/
def km (x y : K) : K :=
  let (a, b, c) := x
  let (d, e, f) := y
  (a*d-b*f-c*e, a*e+b*d-b*f-c*e-c*f, a*f+b*e+c*d-c*f)

private lemma assoc (x y z : K) : km x (km y z) = km (km x y) z := by
  ext <;> simp only [km] <;> ring

private lemma distrib (x y z : K) : km (x+y) z = km x z + km y z := by
  ext <;> simp only [km, Prod.fst_add, Prod.snd_add] <;> ring

def left (x : K) : K →+ K := AddMonoidHom.mk' (km x) (by
  intro y z
  ext <;> simp only [km, Prod.fst_add, Prod.snd_add] <;> ring)

private lemma norm_mul (x y : K) : C (km x y) = C x * C y := by
  simp only [C, km]
  ring

def oneK : K := (1, 0, 0)

def t : Fin 5 → K := ![(2, 2, 2), (1, 2, 1), (1, 3, 1), (1, 1, 0), (0, 2, 4)]

def col (j : Fin 5) : Fin 3 → K := ![oneK - t j, t j, km (t j) (t j) - t j]

/-- The coefficient of site i in the check with roots k, l. -/
def factor (k i : Site) : K :=
  let r : Site → K := fun j =>
    Fin.addCases (m := 3) (n := 5) (motive := fun _ => K) ![0, oneK, 0] t j
  if i = 2 then if k = 2 then 0 else oneK
  else if k = 2 then oneK else r i - r k

def coeff (k l i : Site) := km (factor k i) (factor l i)

private lemma roots : ∀ k l i, i = k ∨ i = l → coeff k l i = 0 := by decide +kernel

private lemma squares : ∀ k l i, i ≠ k → i ≠ l → C (coeff k l i) ^ 2 = 1 := by
  decide +kernel

private lemma interpolate : ∀ k l j, coeff k l (Fin.natAdd 3 j) =
    km (coeff k l 0) (col j 0) + km (coeff k l 1) (col j 1) +
      km (coeff k l 2) (col j 2) := by decide +kernel

/-- Free coordinates at sites 3 through 7. The other three are pivots. -/
def extendX : X →+ (Site → K) := AddMonoidHom.mk'
  (fun x k => Fin.addCases (m := 3) (n := 5) (motive := fun _ => K)
    (fun i => -∑ j, left (col j i) (x j)) x k)
  (by
    intro x y
    funext i
    refine Fin.addCases (m := 3) (n := 5) ?_ ?_ i
    · intro i
      simp only [Pi.add_apply, Fin.addCases_left, map_add, sum_add_distrib, neg_add]
    · intro j
      simp only [Pi.add_apply, Fin.addCases_right])

lemma extendX_inj : Function.Injective extendX := by
  intro x y e
  funext j
  simpa [extendX, Fin.addCases_right] using congrFun e (Fin.natAdd 3 j)

private lemma parity (k l : Site) (x : X) :
    ∑ i, left (coeff k l i) (extendX x i) = 0 := by
  rw [Fin.sum_univ_add (a := 3) (b := 5), Fin.sum_univ_three]
  simp only [extendX, AddMonoidHom.mk'_apply, Fin.addCases_left, Fin.addCases_right,
    map_neg, map_sum, ← neg_add, ← sum_add_distrib]
  apply neg_add_eq_zero.mpr
  apply sum_congr rfl
  intro j _
  simp only [left, AddMonoidHom.mk'_apply, interpolate, distrib, assoc]
  rfl

private lemma equal_sq (x : X) (s : Finset Site) (hs : s.card = 4)
    (h : ∀ i ∉ s, extendX x i = 0) (a b : Site) (ha : a ∈ s) (hb : b ∈ s) :
    C (extendX x a)^2 = C (extendX x b)^2 := by
  by_cases e : a = b
  · rw [e]
  obtain ⟨k, l, _, kl⟩ := card_eq_two.mp (show ((s.erase a).erase b).card = 2 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e, hb⟩), card_erase_of_mem ha, hs])
  have n (i : Site) (hi : i = a ∨ i = b) : i ≠ k ∧ i ≠ l := by
    have t : i ∉ (s.erase a).erase b := by simp only [mem_erase]; grind
    simpa [kl] using t
  have z := parity k l x
  rw [← sum_subset (subset_univ ({a, b} : Finset Site)) (by
    intro i _ hi
    by_cases g : i ∈ s
    · have m : i ∈ (s.erase a).erase b := by simp at hi; simp [hi, g]
      rw [kl] at m
      rw [roots k l i (by simpa using m)]
      change km 0 _ = 0
      simp [km]
    rw [h i g, map_zero]), sum_pair e, add_eq_zero_iff_eq_neg] at z
  have u := congrArg (fun w => C w ^ 2) z
  have neg_sq : ∀ w : K, C (-w) ^ 2 = C w ^ 2 := by decide +kernel
  simp only [left, AddMonoidHom.mk'_apply, neg_sq, norm_mul, mul_pow,
    squares k l a (n a (.inl rfl)).1 (n a (.inl rfl)).2,
    squares k l b (n b (.inr rfl)).1 (n b (.inr rfl)).2, one_mul] at u
  exact u

theorem sparse (x : X) (s : Finset Site) (hs : s.card ≤ 4)
    (h : ∀ i ∉ s, extendX x i = 0) :
    x = 0 ∨ s.card = 4 ∧ ∀ a ∈ s, ∀ b ∈ s, C (extendX x a)^2 = C (extendX x b)^2 := by
  by_cases e : x = 0
  · exact .inl e
  obtain ⟨t, st, ht⟩ := exists_superset_card_eq hs (by decide)
  have eqs := equal_sq x t ht (fun i hi => h i (mt (@st i) hi))
  have sub : t ⊆ s := by
    intro a ha
    by_contra hn
    apply e
    apply extendX_inj
    rw [map_zero]
    funext b
    by_cases hb : b ∈ s
    · have z := eqs b a (st hb) ha
      rw [h a hn, (C_zero _).mpr rfl, zero_pow (by decide : 2 ≠ 0)] at z
      exact (C_zero _).mp (eq_zero_of_pow_eq_zero z)
    exact h b hb
  exact .inr ⟨by rw [Subset.antisymm st sub, ht], fun a ha b hb => eqs a b (st ha) (st hb)⟩

end Shannon.Four
