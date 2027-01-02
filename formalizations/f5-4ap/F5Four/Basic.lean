module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Codes and growth for four-term progressions -/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- In a four-term progression contained in the set, the step must vanish. -/
def FourAPFree {n : ℕ} (s : Set (Fin n → ZMod 5)) : Prop :=
  ∀ x d, x ∈ s → x + d ∈ s → x + 2 • d ∈ s → x + 3 • d ∈ s → d = 0

/-- The maximum cardinality of a four-term-progression-free subset of 𝔽₅ⁿ. -/
def r4 (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Set (Fin n → ZMod 5), FourAPFree s ∧ s.ncard = k}

/-- Θ(P₅,₄), the supremum of the positive-dimensional rates. -/
def theta54 : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ r = (r4 n : ℝ) ^ (n⁻¹ : ℝ)}

/-- The graph of the norm cubic plus the anisotropic binary quadratic form. -/
def normGraph : Set (Fin 6 → ZMod 5) :=
  {z | let a := z 0
       let b := z 1
       let c := z 2
       z 5 = a^3 - 2*a^2*c + a*b^2 + 3*a*b*c + a*c^2 - b^3 - b*c^2 + c^3
         + ((z 3)^2 - 2*(z 4)^2)}

namespace Four

abbrev F := ZMod 5
abbrev Word (n : ℕ) := Fin n → F

/-- Role order 1, 2, 4, 3 makes (a, c) and (b, d) the opposite pairs.
The progression in the usual order is a, b, d, c. -/
def Line {G : Type} [AddCommGroup G] (a b c d : G) : Prop :=
  d = b + (b - a) ∧ c = d + (b - a)

variable {ι κ G H : Type} [AddCommGroup G] [AddCommGroup H] {m n : ℕ}

lemma line_self (a : G) : Line a a a a := by simp [Line]

lemma Line.apply {a b c d : ι → G} (h : Line a b c d) (i : ι) :
    Line (a i) (b i) (c i) (d i) := ⟨congrFun h.1 i, congrFun h.2 i⟩

lemma Line.of_apply {a b c d : ι → G} (h : ∀ i, Line (a i) (b i) (c i) (d i)) :
    Line a b c d := ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩

lemma Line.map {a b c d : G} (h : Line a b c d) (f : G →+ H) :
    Line (f a) (f b) (f c) (f d) := by
  rw [h.2, h.1]; simp only [Line, map_add, map_sub, and_self]

/-- An indexed code. All four indices, including repetitions, are tested. -/
def Code (w : ι → G) : Prop :=
  ∀ a b c d, Line (w a) (w b) (w c) (w d) → a = b ∧ a = c ∧ a = d

variable {w : ι → G}

lemma Code.inj (h : Code w) : Function.Injective w :=
  fun a b e => (h a b b b (by rw [e]; exact line_self _)).1

lemma Code.free {w : ι → Word n} (h : Code w) : FourAPFree (Set.range w) := by
  rintro x d ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
  have l : Line (w a) (w b) (w e) (w c) := by
    rw [ha, hb, he, hc]
    constructor <;> abel
  rw [← (h a b e c l).1, ha] at hb
  exact add_left_cancel (by simpa using hb.symm : x + d = x + 0)

lemma code_of_free {s : Set (Word n)} (h : FourAPFree s) :
    Code (Subtype.val : s → Word n) := by
  intro a b c d l
  have e := h a (b.val - a.val) a.property
    (by simp)
    (by convert d.property using 1; rw [l.1]; abel)
    (by convert c.property using 1; rw [l.2, l.1]; abel)
  have p := (sub_eq_zero.mp e).symm
  exact ⟨Subtype.ext p, Subtype.ext (by rw [l.2, l.1, e, p]; simp),
    Subtype.ext (by rw [l.1, e, p]; simp)⟩

lemma Code.append {w : ι → Word m} {v : κ → Word n} (h : Code w) (g : Code v) :
    Code (fun z : ι × κ => Fin.append (w z.1) (v z.2)) := by
  intro a b c d l
  have e := h a.1 b.1 c.1 d.1 (.of_apply fun i => by
    simpa only [Fin.append_left] using l.apply (Fin.castAdd n i))
  have f := g a.2 b.2 c.2 d.2 (.of_apply fun i => by
    simpa only [Fin.append_right] using l.apply (Fin.natAdd m i))
  exact ⟨Prod.ext e.1 f.1, Prod.ext e.2.1 f.2.1, Prod.ext e.2.2 f.2.2⟩

private lemma bounded (n : ℕ) :
    5^n ∈ upperBounds {k | ∃ s : Set (Word n), FourAPFree s ∧ s.ncard = k} := by
  rintro _ ⟨s, _, rfl⟩
  simpa [Word, F, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using s.ncard_le_card

lemma free_le {s : Set (Word n)} (h : FourAPFree s) : s.ncard ≤ r4 n :=
  le_csSup ⟨_, bounded n⟩ ⟨s, h, rfl⟩

lemma Code.le {w : ι → Word n} [Fintype ι] (h : Code w) : Fintype.card ι ≤ r4 n := by
  simpa only [Set.ncard_range_of_injective h.inj, Nat.card_eq_fintype_card] using free_le h.free

private lemma singleton_free (n : ℕ) : FourAPFree ({0} : Set (Word n)) := by
  rintro x d (rfl : x = 0) hd _ _
  simpa using hd

lemma one_le (n : ℕ) : 1 ≤ r4 n := by
  simpa using free_le (singleton_free n)

lemma best (n : ℕ) : ∃ s : Set (Word n), FourAPFree s ∧ s.ncard = r4 n :=
  Nat.sSup_mem (s := {k | ∃ s : Set (Word n), FourAPFree s ∧ s.ncard = k})
    ⟨_, _, singleton_free n, rfl⟩ ⟨_, bounded n⟩

lemma mul_le (m n : ℕ) : r4 m * r4 n ≤ r4 (m+n) := by
  classical
  obtain ⟨s, hs, es⟩ := best m
  obtain ⟨t, ht, et⟩ := best n
  have h := ((code_of_free hs).append (code_of_free ht)).le
  simpa only [Fintype.card_prod, Set.fintypeCard_eq_ncard, es, et] using h

private lemma upper (n : ℕ) : r4 n ≤ 5^n :=
  bounded n (best n)

private lemma rate_bdd :
    5 ∈ upperBounds {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = (r4 n : ℝ) ^ (n⁻¹ : ℝ)} := by
  rintro _ ⟨n, hn, rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' (by norm_num) (n := n)
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  exact_mod_cast upper n

lemma rate_le (hn : 0 < n) : (r4 n : ℝ) ^ (n⁻¹ : ℝ) ≤ theta54 :=
  le_csSup ⟨5, rate_bdd⟩ ⟨n, hn, rfl⟩

lemma theta_pos : 0 < theta54 :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast one_le 1 : 0 < (r4 1 : ℝ)) _)
    (rate_le (by decide : 0 < 1))

lemma card_le (n : ℕ) : (r4 n : ℝ) ≤ theta54 ^ n := by
  by_cases hn : 0 < n
  case neg =>
    obtain rfl := Nat.eq_zero_of_not_pos hn
    simpa using (Nat.cast_le (α := ℝ)).mpr (upper 0)
  have h := pow_le_pow_left₀ (by positivity) (rate_le hn) n
  rwa [Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h

/-- Fekete's lemma applied to the negatives of the log sizes. -/
theorem growth :
    Tendsto (fun n : ℕ => (r4 n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 theta54) := by
  have pos (n : ℕ) : 0 < (r4 n : ℝ) := by exact_mod_cast (show 0 < r4 n from one_le n)
  let u (n : ℕ) := -Real.log (r4 n)
  have h : Subadditive u := by
    intro m n
    have t := Real.log_le_log (mul_pos (pos m) (pos n)) (by exact_mod_cast mul_le m n :
      (r4 m : ℝ) * r4 n ≤ r4 (m+n))
    rw [Real.log_mul (pos m).ne' (pos n).ne'] at t
    simpa only [u, neg_add] using neg_le_neg t
  have hb : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-Real.log 5, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl|hn
    · simpa using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)
    rw [le_div_iff₀ (by positivity : 0 < (n : ℝ))]
    have t := Real.log_le_log (pos n) (by exact_mod_cast upper n : (r4 n : ℝ) ≤ 5^n)
    rw [Real.log_pow] at t
    simpa only [u, neg_mul, mul_neg, mul_comm] using neg_le_neg t
  have lim : Tendsto (fun n : ℕ => (r4 n : ℝ) ^ (n⁻¹ : ℝ)) atTop
      (𝓝 (Real.exp (-h.lim))) := by
    simpa only [u, Real.rpow_def_of_pos (pos _), neg_mul, neg_neg, div_eq_mul_inv] using
      (h.tendsto_lim hb).neg.rexp
  have eq : Real.exp (-h.lim) = theta54 := by
    refine le_antisymm (le_of_tendsto lim ((eventually_gt_atTop 0).mono fun _ hn => rate_le hn))
      (csSup_le ⟨_, 1, by decide, rfl⟩ ?_)
    rintro _ ⟨n, hn, rfl⟩
    simpa only [u, Real.rpow_def_of_pos (pos n), neg_mul, neg_neg, div_eq_mul_inv] using
      Real.exp_le_exp.mpr (neg_le_neg (h.lim_le_div hb hn.ne'))
  rwa [eq] at lim

lemma large {x : ℝ} (hx : 0 ≤ x) (lt : x < theta54) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Word n), FourAPFree s ∧ x^n < s.ncard := by
  filter_upwards [eventually_gt_atTop 0, growth.eventually (lt_mem_nhds lt)] with n hn hx'
  obtain ⟨s, h, e⟩ := best n
  refine ⟨s, h, ?_⟩
  have t := pow_lt_pow_left₀ hx' hx hn.ne'
  rwa [e, ← Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ r4 n by positivity) hn.ne']

end Four
end Shannon
