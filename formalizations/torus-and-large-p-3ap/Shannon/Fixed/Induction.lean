module

public import Shannon.Fixed.Powers

@[expose] public section

/-! # Every fixed power of two has an exponential cost -/

namespace Shannon.Dyad
open Finset
open scoped BigOperators

lemma double_thin {m : ℕ} [NeZero m] (hm : ∃ k : ℕ, m*2 = 2^k)
    (h : Thin (m*2)) : Thin (m*2*2) := by
  obtain ⟨a,ha,ha',ind⟩ := h
  obtain ⟨β,hβ,hβ',freq⟩ := Row.infrequent hm
  let q := ((m*2:ℕ):ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ m*2 from NeZero.pos (m*2))
  have hp : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (show 0 < 1/q by positivity) hβ'
  rw [lt_div_iff₀ hp,mul_comm] at hd
  have hd' : 0 < d := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero,mul_one] at hd
    exact hd.not_ge hq
  let R := max a (q * β^d)
  have hl : 0 < R := ha.trans_le (le_max_left ..)
  refine improve (C := 7) hl (max_lt ha' hd) hd' (fun r A hs => ?_)
  rw [← density_fibers]
  have hx := expect_le_expect (s := univ)
    (fun u _ => Affine.density_le (fiber A u) hm (ind r))
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect] at hx
  refine hx.trans ((add_le_add
    (pow_le_pow_left₀ ha.le (le_max_left a (q * β^d)) r)
    (mul_le_mul_of_nonneg_left (freq _ A hs) (by positivity))).trans ?_)
  have hy := pow_le_pow_left₀ (by positivity : 0 ≤ q * β^d) (le_max_right a (q * β^d)) r
  rw [mul_pow] at hy
  change R^r + q^r * (6*β^(d*r)) ≤ 7*R^r
  rw [pow_mul]
  change q^r * (β^d)^r ≤ R^r at hy
  linarith

theorem fixed (k : ℕ) : Thin (2^(k+1)) := by
  induction k with
  | zero => simpa using thin_two
  | succ k ih =>
    exact double_thin (m := 2^k) ⟨k+1,rfl⟩ ih

end Shannon.Dyad
