module

public import Shannon.TernaryHash

@[expose] public section

/-!
# Ternary corners and integer labels

The weak relation encodes the three pairwise equalities on the axes
of a zero-sum cell. For integer labels, equal norms make such a triple
diagonal. Passing to words of one type costs only a polynomial factor.
-/

namespace Shannon.TernaryCorner
open Finset Filter

abbrev Trit := ZMod 3
abbrev Cell := Trit × Trit

/-- The three roles in order are (x,y), (x,y+d), (x+d,y). -/
def corner : Weak Cell := fun a b c =>
  a.1 = b.1 ∧ a.2 = c.2 ∧ b.1 + b.2 = c.1 + c.2

theorem corner_diag (a : Cell) : corner a a a := ⟨rfl, rfl, rfl⟩

theorem corner_iff (a b c : Cell) :
    corner a b c ↔ ∃ d : Trit, b = (a.1, a.2 + d) ∧ c = (a.1 + d, a.2) := by
  constructor
  · rintro ⟨h,k,l⟩
    refine ⟨b.2 - a.2, Prod.ext h.symm ?_, Prod.ext ?_ k.symm⟩
    · simp
    · change c.1 = a.1 + (b.2 - a.2)
      rw [h, k, ← add_sub_assoc, l, add_sub_cancel_right]
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨rfl, rfl, by dsimp; ring⟩

/-- A set of points in the product of two n-dimensional vector spaces. -/
def CornerFree {n : ℕ} (s : Finset ((Fin n → Trit) × (Fin n → Trit))) : Prop :=
  ∀ x y d, (x,y) ∈ s → (x+d,y) ∈ s → (x,y+d) ∈ s → d = 0

theorem large_sets {b : ℝ} (hb : 1 ≤ b) (h : b < capacity corner) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset ((Fin n → Trit) × (Fin n → Trit)),
      CornerFree s ∧ b ^ n < (#s : ℝ) := by
  classical
  filter_upwards [eventually_large_codes hb h] with n hn
  obtain ⟨ι,inst,w,hw,hc⟩ := hn
  let f (i : ι) := (fun k => (w i k).1, fun k => (w i k).2)
  have inj : Function.Injective f := by
    intro i j e
    exact hw.injective corner_diag (funext fun k =>
      Prod.ext (congrFun (congrArg Prod.fst e) k) (congrFun (congrArg Prod.snd e) k))
  refine ⟨univ.image f, ?_, by rwa [card_image_of_injective _ inj, card_univ]⟩
  intro x y d ha hc' hb'
  obtain ⟨i,_,hi⟩ := mem_image.mp ha
  obtain ⟨j,_,hj⟩ := mem_image.mp hb'
  obtain ⟨l,_,hl⟩ := mem_image.mp hc'
  have read (t : ι) (u v : Fin n → Trit) (e : f t = (u,v)) (k) :
      w t k = (u k, v k) :=
    Prod.ext (congrFun (congrArg Prod.fst e) k) (congrFun (congrArg Prod.snd e) k)
  have eq := (hw i j l fun k => by
    rw [read _ _ _ hi, read _ _ _ hj, read _ _ _ hl, corner_iff]
    exact ⟨d k,rfl,rfl⟩).1
  subst j
  have e : y = y+d := congrArg Prod.snd (hi.symm.trans hj)
  exact (add_left_cancel ((add_zero y).trans e)).symm

variable {κ D ι E : Type} [Fintype κ]

/-- The squared distance identity for three lifted cells. -/
theorem rigid (u w : ι → κ → ℤ)
    (hu : ∀ i j, ∑ k, (u i k)^2 = ∑ k, (u j k)^2)
    (hw : ∀ i j, ∑ k, (w i k)^2 = ∑ k, (w j k)^2)
    (hs : ∀ i j, ∑ k, (u i k + w i k)^2 = ∑ k, (u j k + w j k)^2)
    {a b c : ι} (hab : u a = u b) (hac : w a = w c)
    (hbc : ∀ k, u b k + w b k = u c k + w c k) :
    u a = u c ∧ w a = w b := by
  have step (k) : w b k = w a k + (u c k - u a k) := by
    have e := hbc k
    rw [← hab, ← hac] at e
    omega
  have hzero : ∑ k, (u c k - u a k)^2 = 0 := by
    calc
      _ = ∑ k, ((u c k)^2 + (w b k)^2 + (u a k + w a k)^2 -
          (u a k)^2 - (w a k)^2 - (u b k + w b k)^2) := by
        apply sum_congr rfl
        intro k _
        rw [← hab, step]
        ring
      _ = 0 := by
        simp only [sum_sub_distrib, sum_add_distrib]
        rw [hu c a, hw b a, hs b a]
        ring
  have eq (k) : u c k - u a k = 0 := by
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp
      hzero k (mem_univ k))
  exact ⟨funext fun k => (sub_eq_zero.mp (eq k)).symm, funext fun k => by rw [step,eq,add_zero]⟩

variable [Fintype E] [DecidableEq E] {n : ℕ}

/-- A word type records the multiplicity of every integer triple. -/
def profile (x : Fin n → E) (e : E) : Fin (n+1) :=
  ⟨Fintype.card {i // x i = e}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_subtype_le (fun i => x i = e))⟩

@[to_additive]
theorem profile_prod {A : Type} [CommMonoid A] (f : E → A)
    {x y : Fin n → E} (h : profile x = profile y) :
    ∏ i, f (x i) = ∏ i, f (y i) := by
  rw [← Fintype.prod_fiberwise' x f, ← Fintype.prod_fiberwise' y f]
  apply prod_congr rfl
  intro e _
  simp only [prod_const, card_univ]
  rw [show Fintype.card {i // x i = e} = Fintype.card {i // y i = e} from
    congrArg Fin.val (congrFun h e)]

/-- Remove subexponential factors in a bound on all powers. -/
theorem absorb {A B K : ℝ} (k : ℕ) (hB : 0 < B) (hK : 0 ≤ K)
    (h : ∀ n : ℕ, 0 < n → A^n ≤ ((n : ℝ)+1)^k * (K * B^n)) : A ≤ B := by
  by_contra! hn
  have hp := hB.trans hn
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k ((one_lt_div hB).mpr hn)).const_mul
    ((2 : ℝ)^k * K)
  rw [mul_zero] at t
  obtain ⟨n,hn',small⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (t.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), div_pow, lt_div_iff₀ (by positivity)] at small
  have large : (n : ℝ) + 1 ≤ 2*n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    linarith
  apply (not_lt_of_ge (h n hn'))
  calc
    _ ≤ (2*(n : ℝ))^k * (K * B^n) := by gcongr
    _ = (2^k * K * (n : ℝ)^k) * B^n := by rw [mul_pow]; ring
    _ < A^n := small

end Shannon.TernaryCorner
