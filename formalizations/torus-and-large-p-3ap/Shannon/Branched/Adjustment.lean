module

public import Shannon.Branched.Settlement

@[expose] public section

/-! # Immediate payments and the two terms of an expanded read -/

namespace Shannon.Probe.Bin.Row
noncomputable section

variable {r : Row} {m : Bool} {i : ℕ}

lemma solvent (h : r.valid) (hi : r.k ≤ i) :
    (2*r.e+r.ext)*N*2 ≤ r.win false i := by
  have he : (2*r.e+r.ext)*N ≤ D*N := Nat.mul_le_mul_right N h.2.2.2.1
  have hf := h.2.2.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)
  rw [show 2*r.a*N=r.a*(2*N) by ring] at hf
  simp only [win,ordinary,t,size,Bool.false_eq_true,ite_false,Nat.zero_mul,Nat.sub_zero]
  apply le_add_right
  omega

lemma adjustment (h : r.valid) (c : ℝ) :
    ((r.cash m i).2 : ℝ) + (r.cash m i).1*(2+c) = r.win m i + 2*D*N*r.adj m i c := by
  have h₁ : (r.e:ℝ) = D*r.center := by
    rw [mul_comm]
    exact (div_eq_iff Dpos.ne').mp (amounts h).1
  have h₂ : (r.ext:ℝ) = D*(3/5*r.center) := by
    rw [mul_comm]
    exact (div_eq_iff Dpos.ne').mp (amounts h).2
  cases m
  · by_cases hi : r.k ≤ i
    · change ((↑(r.win false i - (if r.k ≤ i then (2*r.e+r.ext)*N*2 else 0)):ℝ) +
        (↑(if r.k ≤ i then r.e*N*2 else 0):ℝ)*(2+c)) = _
      simp only [adj,Bool.false_eq_true,ite_false,ite_eq_left hi,Nat.cast_sub (solvent h hi)]
      push_cast
      rw [h₁,h₂]
      ring
    simp [win,cash,hi,adj]
  simp [cash,win,adj]

/-- We use the logarithmic minorant for a reciprocal at each of two
prices. The additional quantity in field zero is already normalized. -/
lemma base_bound (h : r.valid) (w : ℕ → ℝ) (L : Acc) (c y : ℝ)
    (hy : 0 < y) (hc : 0 ≤ c)
    (h₀ : w 0 ≤ 1/y) (h₁ : w 0 + w 1 ≤ 2.125/((2+c)*y)) :
    let v := L.den*D*(2.125/((2+c)*y))
    form w (fun j => r.base m L j i) ≤
      form w (fun j => r.ordinary m i (prim (L.value j) r.a (size m))) +
      2*r.a*v*r.win m i + 4*r.a*D*N*v*r.adj m i c := by
  let v := (L.den:ℝ)*D*(2.125/((2+c)*y))
  let q := 2+c
  have hq : 0 < q := by unfold q; positivity
  let z := r.cash m i
  have hx : (w 0+w 1)*(z.2*D:ℝ)+w 0*(z.1*21250000:ℝ) ≤
      (2.125/(q*y))*D*((z.2:ℝ)+z.1*q) := by
    apply (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (z.2:ℝ)*D))
      (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (z.1:ℝ)*21250000))).trans_eq
    change 2.125/(q*y)*_+_ = _
    norm_num [D]
    field_simp
    ring
  have hz : (z.2:ℝ)+z.1*q = r.win m i + 2*D*N*r.adj m i c := adjustment h c
  rw [hz] at hx
  dsimp only [base]
  rw [form_add,form_mul,form_split]
  push_cast
  rw [add_assoc]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)*r.a*L.den)).trans_eq
  unfold q
  ring

end
end Shannon.Probe.Bin.Row
