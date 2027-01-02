module

public import Shannon.Pooled.Grid

@[expose] public section

namespace Shannon

/-- Any interval of n consecutive residues, including those crossing zero. -/
theorem interval_gain {m n : ℕ} (hm : Odd m) (lo : m < 2*n) (hi : 10*n ≤ 7*m)
    (a : ZMod m) :
    m/2 + 0.091 * (n - m/2) < capacity (induced (arc m n a)) := by
  have hp : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  have hp' : 0 < (m : ℝ) := by positivity
  have lo' : (m : ℝ) < 2*n := by exact_mod_cast lo
  have hi' : 10*(n : ℝ) ≤ 7*m := by exact_mod_cast hi
  let e : ℝ := 2*n/m-1
  have he : 0 < e := by unfold e; field_simp; linarith
  have hs : e ≤ 0.4 := by unfold e; field_simp; linarith
  have hw : (m:ℝ)*(1+e) = 2*n := by unfold e; field_simp; ring
  have h := (IntervalWitness.linear he hs).transfer hm (by omega : 0 < n) hw.le a
  linarith

end Shannon
