module

public import Shannon.Lift

@[expose] public section

namespace Shannon
noncomputable section
open Filter MeasureTheory Topology

/-- The limit filter along the primes. -/
def throughPrimes : Filter ℕ := atTop ⊓ 𝓟 {p | Nat.Prime p}

instance : throughPrimes.NeBot :=
  frequently_iff_neBot.mp (frequently_atTop.mpr Nat.exists_infinite_primes)

def normalized (m : ℕ) := capacity (P m) / m

lemma ev_prime : ∀ᶠ p in throughPrimes, Nat.Prime p :=
  le_principal_iff.mp (inf_le_right (a := (atTop : Filter ℕ)))

lemma ev_large (n : ℕ) : ∀ᶠ p in throughPrimes, n < p :=
  (eventually_gt_atTop n).filter_mono inf_le_left

lemma ev_odd : ∀ᶠ p in throughPrimes, Odd p := by
  filter_upwards [ev_prime,ev_large 2] with p hp hn
  exact hp.odd_of_ne_two hn.ne'

lemma normalized_lower : IsBoundedUnder (· ≥ ·) throughPrimes normalized := by
  refine isBoundedUnder_of_eventually_ge (a := 0) ?_
  filter_upwards [ev_prime] with p hp
  have : Fact p.Prime := ⟨hp⟩
  exact div_nonneg (zero_le_one.trans (one_le_capacity (P_diag p))) (by positivity)

lemma normalized_upper : IsBoundedUnder (· ≤ ·) throughPrimes normalized := by
  refine isBoundedUnder_of_eventually_le (a := 1) ?_
  filter_upwards [ev_prime] with p hp
  have : Fact p.Prime := ⟨hp⟩
  have h : 0 < p := hp.pos
  apply (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr
  rw [one_mul]
  exact (cyclic p).le_card.trans_eq (congrArg _ (ZMod.card p))

theorem prime_limits :
    liminf normalized throughPrimes ≤ limsup normalized throughPrimes ∧
    limsup normalized throughPrimes ≤ Jinf := by
  refine ⟨liminf_le_limsup normalized_upper normalized_lower,?_⟩
  rw [limsup_le_iff normalized_lower.isCoboundedUnder_le normalized_upper]
  intro b hb
  filter_upwards [ev_prime,(J_tendsto.eventually (gt_mem_nhds hb)).filter_mono
    (show throughPrimes ≤ atTop from inf_le_left)] with p hp ht
  have : Fact p.Prime := ⟨hp⟩
  exact (prime_upper p).trans_lt ht

theorem torus_le_liminf : cT ≤ liminf normalized throughPrimes := by
  apply csSup_le torusRates_nonempty
  rintro _ ⟨d,q,E,hd,hq,hE,h,rfl⟩
  apply le_liminf_of_le normalized_upper.isCoboundedUnder_ge
  filter_upwards [ev_prime,ev_large q] with p hp hqp
  have : Fact p.Prime := ⟨hp⟩
  have hc := hp.coprime_iff_not_dvd.mpr fun e => hqp.not_ge (Nat.le_of_dvd hq e)
  exact h.transfer hc.symm hd hE

theorem Reducible.liminf {d} (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (h : Reducible E) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ Filter.liminf normalized throughPrimes := by
  apply le_liminf_of_le normalized_upper.isCoboundedUnder_ge
  filter_upwards [ev_prime,ev_odd] with p hp ho
  have : Fact p.Prime := ⟨hp⟩
  exact h.transfer ho hd hE

theorem prime_lower {r : ℝ}
    (h : ∀ m : ℕ, Odd m → 3 ≤ m → r * m < capacity (P m)) :
    r ≤ liminf normalized throughPrimes := by
  apply le_liminf_of_le normalized_upper.isCoboundedUnder_ge
  filter_upwards [ev_odd,ev_large 2] with p hp he
  have hp' : 0 < p := by omega
  exact (le_div_iff₀ (by positivity : 0 < (p:ℝ))).mpr (h p hp he).le

end
end Shannon
