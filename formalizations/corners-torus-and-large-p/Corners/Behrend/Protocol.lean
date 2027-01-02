module

public import Corners.Behrend.Grid

/-! # A deterministic number-on-the-forehead protocol -/

public section
noncomputable section
namespace Corners.Behrend
open Real Finset Filter Topology

/-- Count tuples of translates with an uncovered point. -/
lemma cover {H : Type} [AddCommGroup H] [Fintype H] {K : ℕ} (A : Finset H)
    (h : log (Fintype.card H) < K * (A.card:ℝ) / Fintype.card H) :
    ∃ f : Fin K → H, ∀ x : H, ∃ i, x - f i ∈ A := by
  classical
  by_contra! ht
  let g (z : H × (Fin K → ↥(Aᶜ))) := fun i => z.1 - (z.2 i).val
  have hs : Function.Surjective g := by
    intro f
    obtain ⟨x,hx⟩ := ht f
    exact ⟨(x,fun i => ⟨x - f i,mem_compl.mpr (hx i)⟩),funext fun i => sub_sub_cancel _ _⟩
  have hc := Fintype.card_le_of_surjective g hs
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,card_compl] at hc
  let n := (Fintype.card H : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hk := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub A.card_le_univ] at hk
  have hm : 1 ≤ n * ((n-A.card)/n)^K := by
    rw [div_pow,← mul_div_assoc,one_le_div (by positivity)]
    exact hk
  have hv : (n-A.card)/n ≤ exp (-(A.card:ℝ)/n) := by
    rw [sub_div,div_self hn.ne',neg_div]
    linarith only [add_one_le_exp (-((A.card:ℝ)/n))]
  have ha : 0 ≤ (n-A.card)/n :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr A.card_le_univ)) hn.le
  have he := hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hv K) hn.le)
  rw [← exp_nat_mul] at he
  have eq (x : ℝ) : n * exp x = exp (log n+x) := by rw [exp_add,exp_log hn]
  rw [eq,one_le_exp_iff] at he
  change log n < _ / n at h
  rw [neg_div,mul_neg,← mul_div_assoc] at he
  linarith

lemma protocol {N k : ℕ} [NeZero N] (h : log ((N:ℝ)^2) < (2:ℝ)^k * minR N / (N:ℝ)^2) :
    Exactly N k := by
  obtain ⟨A,ha,he⟩ := group_spec (ZMod N)
  obtain ⟨f,hf⟩ := cover (K := 2^k) A (by
    rw [Fintype.card_prod,ZMod.card,← sq,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      ← he,← min_eq_cyclic]
    exact h)
  choose c hc using hf
  let F (x y : ℤ) := c ((x:ZMod N),(y:ZMod N))
  refine ⟨F,fun y z i => decide (↑N-y-z ∈ Set.Icc 1 (N:ℤ) ∧ F (↑N-y-z) y = i),
    fun x z i => decide (↑N-x-z ∈ Set.Icc 1 (N:ℤ) ∧ F x (↑N-x-z) = i),?_⟩
  intro x hx y hy z _
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hu,he⟩,_,he'⟩
    let u := (N:ℤ)-y-z
    let v := (N:ℤ)-x-z
    have h₁ := hc (↑x,↑y)
    have h₂ := hc (↑x,↑v)
    have h₃ := hc (↑u,↑y)
    change c (↑u,↑y) = c (↑x,↑y) at he
    change c (↑x,↑v) = c (↑x,↑y) at he'
    rw [he'] at h₂
    rw [he] at h₃
    let t := f (c (↑x,↑y))
    have eq : (x:ZMod N) - t.1 = (u:ZMod N) - t.1 := by
      apply ha (y₁ := (y:ZMod N)-t.2) (y₂ := (v:ZMod N)-t.2)
      refine ⟨h₁,h₂,h₃,?_⟩
      unfold u v
      push_cast
      abel
    have hd := ((ZMod.intCast_eq_intCast_iff x u N).mp (sub_left_inj.mp eq)).dvd
    simp only [Set.mem_Icc] at hu hx
    have : u - x = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by unfold u; omega)
    unfold u at this
    omega
  · intro h
    rw [show (N:ℤ)-y-z = x by omega,show (N:ℤ)-x-z = y by omega]
    exact ⟨⟨hx,rfl⟩,hy,rfl⟩

/-- The log-quarter factor in the grid construction saves a quarter of
the logarithmic correction in the bit count. -/
theorem communication :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, Exactly N k ∧
      (k:ℝ) + 2 ≤ 2 * rate beta * root N + 3/4 * logb 2 (logb 2 N) + C := by
  obtain ⟨c,hc,h⟩ := lower
  let t := max 1 (3/c)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have htc : 3 ≤ t*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  refine ⟨logb 2 t + 3,?_⟩
  intro N hN
  have : NeZero N := ⟨by omega⟩
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  let L := logb 2 N
  let a := 2 * rate beta * root N
  have h2 : (1:ℝ) < 2 := by norm_num
  have hL : 1 ≤ L := by
    simpa only [logb_self_eq_one h2] using
      (logb_le_logb_of_le h2 (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hN : (2:ℝ) ≤ N))
  have lp := zero_lt_one.trans_le hL
  let x := a + 3/4 * logb 2 L + logb 2 t
  have hx : 0 ≤ x := by
    have := rate_beta.1
    have := root_pos hN'
    have := logb_nonneg h2 hL
    have := logb_nonneg h2 ht
    unfold x a
    positivity
  let k := ⌈x⌉₊
  refine ⟨k,protocol ?_,?_⟩
  · have he : (2:ℝ)^a * L^(3/4:ℝ) * t ≤ (2:ℝ)^k := by
      have h' := rpow_le_rpow_of_exponent_le h2.le (Nat.le_ceil x)
      rw [rpow_natCast] at h'
      apply le_trans _ h'
      unfold x
      rw [rpow_add (by norm_num),rpow_add (by norm_num),mul_comm (3/4:ℝ),
        rpow_mul (by norm_num : (0:ℝ) ≤ 2) (logb 2 L),
        rpow_logb (by norm_num) (by norm_num) lp,rpow_logb (by norm_num) (by norm_num) ht']
    have hz : log ((N:ℝ)^2) < t*c*L := by
      rw [log_pow,Nat.cast_ofNat]
      have hg : log (N:ℝ) = L * log 2 :=
        (div_mul_cancel₀ _ (log_pos h2).ne').symm
      rw [hg]
      nlinarith [mul_le_mul_of_nonneg_right htc lp.le,
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (lt_trans zero_lt_one h2)) lp.le]
    apply hz.trans_le
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul he (h N hN) (by positivity) (by positivity))
    rw [neg_mul,rpow_neg (by norm_num)]
    have hL' : L^(3/4:ℝ)*L^(1/4:ℝ) = L := by
      rw [← rpow_add lp,show (3/4:ℝ)+1/4 = 1 by norm_num,rpow_one]
    change _ ≤ (2:ℝ)^a * L^(3/4:ℝ) * t * (c * (N:ℝ)^2 * L^(1/4:ℝ) * ((2:ℝ)^a)⁻¹)
    field_simp
    exact hL'.symm.le
  · change (⌈x⌉₊:ℝ) + 2 ≤ a + 3/4 * logb 2 L + _
    linarith only [Nat.ceil_lt_add_one hx,show x = a + 3/4 * logb 2 L + logb 2 t from rfl]

end Corners.Behrend
