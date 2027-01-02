module

public import Shannon.Witnesses
public import Shannon.Lists

@[expose] public section

/-! # A single ordered alphabet for all odd moduli -/

namespace Shannon
open MeasureTheory Alphabet

theorem odd_witness {r : ℝ} (hr : 0 < r) (h : r < @Alphabet.cost separate full) :
    ∃ d : ℕ, 0 < d ∧ ∃ E : Set (Torus d), MeasurableSet E ∧ r^d < volume.real E ∧
      ∀ (m : ℕ) [NeZero m], Odd m →
        (∀ t, Reducible (grid (m := m) t ⁻¹' E)) ∧
        OrderedList m d ⌈(m:ℝ)^d * volume.real E⌉₊ := by
  let _ : Policy := separate
  obtain ⟨d,k,s,hd,E,hE,_,hs,hv⟩ := priced_witness hr h
  refine ⟨d,hd,E,hE,hv,?_⟩
  intro m _ hm
  have ho := Captures.on_grid (s := s) hs hm
  refine ⟨ho,?_⟩
  obtain ⟨F,hF,hn⟩ := sample_reducible hE ho
  exact hF.toList hm (Nat.ceil_le.mpr hn)

lemma odd_witness_rate {m : ℕ} [NeZero m] (hm : Odd m) {r : ℝ} (hr : 0 < r)
    (h : r < @Alphabet.cost separate full) : r*m < capacity (P m) := by
  obtain ⟨d,hd,E,_,hv,ho⟩ := odd_witness hr h
  have hm₀ := NeZero.pos m
  have hp := one_le_capacity (P_diag m)
  apply lt_of_pow_lt_pow_left₀ d (by linarith : 0 ≤ capacity (P m))
  rw [mul_comm,mul_pow]
  exact (mul_lt_mul_of_pos_left hv (by positivity)).trans_le
    ((Nat.le_ceil _).trans ((ho m hm).2.bound hd))

end Shannon
