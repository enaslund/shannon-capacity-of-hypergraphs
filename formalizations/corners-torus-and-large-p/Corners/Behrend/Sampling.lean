module

public import Corners.Behrend.Cyclic
public import Corners.Trim

/-!
# Sampling a corner-lifting block on an interval

The short-return argument is adapted from Shannon.Behrend (Apache-2.0).
We sample just over half the interval so that equality of sums in the
cyclic group is equality in the integers.
-/

public section
noncomputable section
namespace Corners.Behrend

open MeasureTheory Finset
open scoped Classical

lemma pi_volume {α : Type} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    (E : Set α) (n : ℕ) :
    volume.real (Set.univ.pi fun _ : Fin n => E) = volume.real E ^ n := by
  rw [measureReal_def, volume_pi, Measure.pi_pi]
  simp [measureReal_def]
variable {n N q : ℕ} {η : ℝ}

lemma avoid_returns (n : ℕ) (hq : 0 < q) (hη : 0 < η)
    (h : (N:ℝ) * (2*η)^n < 1) :
    ∃ α : Torus n, ∀ r : ℕ, 0 < r → r ≤ N → η < ‖q • r • α‖ := by
  let B : Set (Torus n) := Set.univ.pi (fun _ => Metric.closedBall 0 η)
  have hb : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_closedBall)
  have hv : volume.real B ≤ (2*η)^n := by
    unfold B
    rw [pi_volume, measureReal_def, AddCircle.volume_closedBall,
      ENNReal.toReal_ofReal (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) _
  let S (r : ℕ) := (fun x : Torus n => (q*r) • x) ⁻¹' B
  have hu (r) (hr : r ∈ Icc 1 N) : volume.real (S r) ≤ (2*η)^n := by
    have hq' := Nat.mul_pos hq (mem_Icc.mp hr).1
    have hp : MeasurePreserving (fun x : Torus n => (q*r) • x) :=
      volume_preserving_pi (f := fun _ : Fin n => (fun x : UnitAddCircle => (q*r) • x))
        (fun _ => nsmul_preserves hq')
    exact (hp.measureReal_preimage hb.nullMeasurableSet).trans_le hv
  have ht := (measureReal_biUnion_finset_le (μ := volume) (Icc 1 N) S).trans (sum_le_sum hu)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at ht
  have hne : (⋃ r ∈ Icc 1 N, S r)ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro he
    rw [he,probReal_univ] at ht
    exact h.not_ge ht
  obtain ⟨α,hα⟩ := hne
  refine ⟨α,fun r hr hr' => lt_of_not_ge fun hn => hα ?_⟩
  rw [smul_smul] at hn
  refine Set.mem_iUnion₂.mpr ⟨r,mem_Icc.mpr ⟨hr,hr'⟩,?_⟩
  intro i _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hη.le).mp hn i

lemma grid_code [NeZero N] {K : Block n} (h : Small q η K)
    {α : Torus n} (hα : ∀ r : ℕ, 0 < r → r ≤ N → η < ‖q • r • α‖)
    {A : Finset (ℕ × ℕ)} (t : Torus n × Torus n)
    (ha : ∀ z ∈ A, (z.1 • α + t.1,z.2 • α + t.2) ∈ K ∧ 2*z.1 < N ∧ 2*z.2 < N) :
    Code (fun i : A => (i.val.1 : ZMod N)) (fun i => (i.val.2 : ZMod N)) := by
  have inj {x y : ℕ} (hx : x < N) (hy : y < N) (h : (x:ZMod N) = y) : x = y := by
    rw [← ZMod.val_natCast_of_lt hx,h,ZMod.val_natCast_of_lt hy]
  rintro ⟨⟨x,y⟩,hi⟩ ⟨⟨u,v⟩,hj⟩ ⟨⟨z,w⟩,hk⟩ hx hy he
  obtain ⟨a,b,c⟩ := ha _ hi
  obtain ⟨d,e,f⟩ := ha _ hj
  obtain ⟨g,l,m⟩ := ha _ hk
  dsimp only at *
  have j : x = z := inj (by omega) (by omega) hx
  have k : y = v := inj (by omega) (by omega) hy
  subst z v
  rw [← Nat.cast_add,← Nat.cast_add] at he
  have eq : u + y = x + w := inj (by omega) (by omega) he
  have st : u • α - x • α = w • α - y • α := by
    rw [sub_eq_sub_iff_add_eq_add,← add_smul,← add_smul,eq,add_comm x]
  have sm := h _ _ (u • α - x • α) a (by
    rw [show x • α + t.1 + (u • α - x • α) = u • α + t.1 by abel]; exact d) (by
    rw [st,show y • α + t.2 + (w • α - y • α) = w • α + t.2 by abel]; exact g)
  have xu : x = u := by
    rcases lt_trichotomy x u with h|h|h
    · have hb := hα (u-x) (by omega) (by omega)
      rw [sub_nsmul _ h.le,← sub_eq_add_neg] at hb
      exact (hb.not_ge sm.le).elim
    · exact h
    · have hb := hα (x-u) (by omega) (by omega)
      rw [sub_nsmul _ h.le,← sub_eq_add_neg,← neg_sub,smul_neg,norm_neg] at hb
      exact (hb.not_ge sm.le).elim
  have yw : y = w := by omega
  subst u w
  exact ⟨rfl,rfl⟩

lemma sample [NeZero N] {K : Block n} (hK : MeasurableSet K)
    (h : Small q η K) (hq : 0 < q) (hη : 0 < η) (he : (N:ℝ) * (2*η)^n < 1) :
    (N:ℝ)^2 * volume.real K ≤ 4 * minR N := by
  obtain ⟨α,hα⟩ := avoid_returns n hq hη he
  let m := (N+1)/2
  let I := range m ×ˢ range m
  let f := K.indicator (1 : Torus n × Torus n → ℝ)
  let u (z : ℕ × ℕ) := (z.1 • α,z.2 • α)
  have hi : Integrable f := (integrable_const (1:ℝ)).indicator hK
  have hx (z) (_ : z ∈ I) := hi.comp_add_left (u z)
  obtain ⟨t,ht⟩ := exists_integral_le (integrable_finsetSum I hx)
  rw [integral_finsetSum I hx] at ht
  simp_rw [integral_add_left_eq_self] at ht
  rw [sum_const,show I.card = m*m by simp [I],nsmul_eq_mul,Nat.cast_mul,← sq,
    show (∫ z, f z) = volume.real K from integral_indicator_one hK] at ht
  let A := I.filter (fun z => u z + t ∈ K)
  have ha (z) (hz : z ∈ A) : (z.1 • α + t.1,z.2 • α + t.2) ∈ K ∧
      2*z.1 < N ∧ 2*z.2 < N := by
    obtain ⟨g,s⟩ := mem_filter.mp hz
    simp only [I,mem_product,mem_range,m] at g
    exact ⟨s,by omega,by omega⟩
  have hc : A.card ≤ groupR (ZMod N) := by
    simpa only [Fintype.card_coe] using (grid_code h hα t ha).card_group
  have h' : (m:ℝ)^2 * volume.real K ≤ minR N := by
    rw [min_eq_cyclic]
    refine ht.trans (le_trans ?_ (Nat.cast_le.mpr hc))
    unfold A
    rw [card_filter,Nat.cast_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro z _
    by_cases h : u z + t ∈ K <;> simp [f,h]
  have l : (N:ℝ) ≤ 2*m := by exact_mod_cast show N ≤ 2*m by unfold m; omega
  linarith only [h',mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) l 2)
    (measureReal_nonneg (μ := volume) (s := K))]

theorem transfer [NeZero N] {d : ℕ} {S : Block d} (hd : 0 < d) (hq : 0 < q)
    (hS : MeasurableSet S) (h : Steps q S) (k : ℕ) (hk : 0 < k) :
    (N:ℝ)^2 * volume.real S ^ k ≤
      (1+16*↑(k*d)*(N:ℝ)^(2/(↑(k*d):ℝ))) * (4 * minR N) := by
  let n := k*d
  have hn := Nat.mul_pos hk hd
  have hN := NeZero.pos N
  let a := (N:ℝ)^((n:ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have he : (N:ℝ)*(2*(1/(4*a)))^n < 1 := by
    rw [show 2*(1/(4*a)) = (1/2)/a by ring,div_pow,
      show a^n = N from Real.rpow_inv_natCast_pow (by positivity) hn.ne',
      mul_div_cancel₀ _ (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  obtain ⟨K,_,hK,hv,hs⟩ := (h.height.tensor k).shell (tensor_measurable k hS)
    (by positivity) (by positivity : 0 < 1/(4*a))
  have ht := sample hK hs hq (by positivity) he
  have e : 1+↑k*↑d/(1/(4*a))^2 = 1+16*↑(k*d)*(N:ℝ)^(2/(↑(k*d):ℝ)) := by
    rw [show 2/(↑(k*d):ℝ) = (↑n:ℝ)⁻¹ * ↑(2:ℕ) by unfold n; push_cast; ring,
      Real.rpow_mul_natCast (by positivity),← Nat.cast_mul]
    change 1+↑(k*d)/(1/(4*a))^2 = 1+16*↑(k*d)*a^2
    field_simp; ring
  rw [tensor_volume k hS,e] at hv
  apply (mul_le_mul_of_nonneg_left hv (sq_nonneg (N:ℝ))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Corners.Behrend
