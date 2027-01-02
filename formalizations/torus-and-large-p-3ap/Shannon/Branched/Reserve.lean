module

public import Shannon.Branched.Expanded

@[expose] public section

/-!
# Reserve tests

Keep at most three fifths of the middle payment. Charging for the
corresponding initial interval is valid because the continuation price
is increasing there. All the tests in the two averages are independent.
-/

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral
open scoped BigOperators
variable [regime : Policy] {V : Prices} {e : ℝ}

namespace Mix
variable (M : Mix V)

def mean (f : Probe V → ℝ) := ∑ i, M.w i * f (M.p i)

@[simp] lemma mean_const (t : ℝ) : M.mean (fun _ => t) = t := by
  rw [mean,← Finset.sum_mul,M.total,one_mul]

lemma mean_mono {f g : Probe V → ℝ} (h : ∀ x, f x ≤ g x) :
    M.mean f ≤ M.mean g := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (M.nonneg i)

lemma integrate (f : Probe V → ℝ → ℝ) (h : ∀ P, Mesh.LocalInt (f P)) (l u) :
    Mesh.LocalInt (fun x => M.mean fun P => f P x) ∧
    (∫ t in l..u, M.mean fun P => f P t) = M.mean (fun P => ∫ t in l..u, f P t) := by
  have hi (x y : ℝ) (i : M.I) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun t => M.w i * f (M.p i) t) volume x y := (h _ _ _).const_mul _
  unfold mean
  exact ⟨fun x y => by
    convert IntervalIntegrable.sum _ (hi x y) using 1; ext; simp,by
    rw [intervalIntegral.integral_finsetSum (hi l u)]
    simp_rw [intervalIntegral.integral_const_mul]⟩

def gross (b : Bool) := M.mean (fun P => ∫ t in (0:ℝ)..len b, P.earn b t)

def cap := M.gross false + min (3/5) (M.gross true) - 2

lemma gross_le : M.gross false + M.gross true - 2 ≤ coeff V := by
  have h := M.mean_mono (g := fun _ => coeff V) (le_coeff V)
  rw [mean_const] at h
  simpa only [mean,J,one_mul,add_zero,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,M.total,gross,len,Bool.false_eq_true,ite_false,ite_true] using h
end Mix

def saved (V : Prices) := sSup (insert 0 (Set.range fun M : Mix V => M.cap))

lemma cap_bound (V : Prices) : ∀ x ∈ insert 0 (Set.range fun M : Mix V => M.cap), x ≤ coeff V := by
  rintro x (rfl|⟨M,rfl⟩)
  · exact coeff_nonneg V
  exact le_trans (sub_le_sub (add_le_add le_rfl (min_le_right _ _)) le_rfl) M.gross_le

lemma saved_nonneg (V : Prices) : 0 ≤ saved V := le_csSup ⟨_,cap_bound V⟩ (.inl rfl)
lemma saved_le (V : Prices) : saved V ≤ coeff V :=
  csSup_le ⟨0,.inl rfl⟩ (cap_bound V)
lemma cap_le (M : Mix V) : M.cap ≤ saved V :=
  le_csSup ⟨_,cap_bound V⟩ (.inr ⟨M,rfl⟩)

namespace Mix

variable (M : Mix V)

lemma mean_add (f g : Probe V → ℝ) :
    M.mean (fun P => f P + g P) = M.mean f + M.mean g := by
  simp [mean,mul_add,Finset.sum_add_distrib]

lemma mean_sub (f g : Probe V → ℝ) :
    M.mean (fun P => f P - g P) = M.mean f - M.mean g := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]

lemma mean_mul (a : ℝ) (f : Probe V → ℝ) :
    M.mean (fun P => a * f P) = a * M.mean f := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma mean_value (f : Probe V → Probe V) (b : Bool) (s : ℝ) :
    M.mean (fun P => (f P).earn b s) = (M.map f).value b s := rfl

lemma avg_expanded (T : Probe V) (he : 0 < e) (hs : e ≤ 0.4) (s : ℝ) :
    (∫ t in (0:ℝ)..1+e, M.value false (s-digit t) * T.payoff e 1 0 t) ≤
      2*V.val (interval e)*(M.map (fun P => P.expanded he hs)).value false s := by
  have h := M.mean_mono (fun P => P.expanded_earn T he hs s)
  rw [← (M.integrate _ (fun P => P.receipt_local T hs s) _ _).2,mean_mul,mean_value] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext t
  simp only [value,mean,receipt,Finset.sum_mul,mul_assoc]

lemma avg_regular (he : 0 < e) (hs : e ≤ 0.4) (b : Bool) (s : ℝ) :
    let u := fun t => M.value b (s-flip b t)
    (if b then (∫ t in (0:ℝ)..e, u t) + (∫ t in (0:ℝ)..1-e, u t)
     else (∫ t in (0:ℝ)..1, u t)) ≤
       2*V.val (interval e)*(M.map (fun P => P.expanded he hs)).value b s := by
  have h := M.mean_mono (fun P => (P.straight_payment he hs b s).trans
    (mul_le_mul_of_nonneg_left (P.regular_le he hs b s) (by linarith [V.interval_lower he.le])))
  rw [mean_mul,mean_value] at h
  have hi := fun x => (M.integrate _ (fun P => P.linear_int b s) 0 x).2
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,mean_add,← hi] at h <;> exact h

end Mix

namespace Mix
variable (M : Mix V)

lemma mixed_int (T : Probe V) (hs : e ≤ 0.4) (s : ℝ) :
    Mesh.LocalInt (fun t => M.value false (s-digit t) * T.payoff e 1 0 t) := by
  have h := (M.integrate _ (fun P => P.receipt_local T hs s) 0 1).1
  simpa only [mean,receipt,value,Finset.sum_mul,mul_assoc] using h

lemma local_int (b : Bool) (s : ℝ) :
    Mesh.LocalInt (fun t => M.value b (s-flip b t)) :=
  (M.integrate _ (fun P => P.linear_int b s) 0 1).1

end Mix

lemma final_payment (T : Probe V) (he : 0 < e) (hs : e ≤ 0.4) :
    (∫ x in (1:ℝ)..1+e, T.payoff e 1 0 x) =
      e * ∫ x in (0:ℝ)..1, T.earn true x := by
  rw [integral_congr_Ioo_of_le (g := fun t => T.earn true ((t-1)/e)) (by linarith) ?_,
    integral_comp_sub_right (fun t => T.earn true (t/e)),
    integral_comp_div _ he.ne',sub_self,zero_div,add_sub_cancel_left,div_self he.ne',smul_eq_mul]
  intro x hx
  simp [payoff,indicator,hx.1,hx.2,not_lt.mpr hx.1.le,show ¬x<2*e by linarith [hx.1]]

lemma first_payment (T : Probe V) (he : 0 < e) (hs : e ≤ 0.4) :
    (∫ x in (0:ℝ)..1, T.payoff e 1 0 x) =
      1+e*((∫ x in (0:ℝ)..2, T.earn false x)-2) := by
  have hi := T.loc e 1 0
  have hh := T.payoff_exact he (by linarith) 1 0
  rw [← integral_add_adjacent_intervals (hi _ 1) (hi _ _),T.final_payment he hs] at hh
  simp only [J,one_mul,add_zero] at hh
  linarith


section
variable {M : Mix V} {p : ℝ → ℝ} {s : ℝ}
  (he : 0 < e) (hs : e ≤ 0.4) (hp : Antitone p) (hu : ∀ t, p t ∈ Icc (0:ℝ) 1)
  (h : ∀ t, p t ≤ M.value false (s-t))
include he hs hp hu h

lemma outer_bound (T : Probe V) :
    let y := p (2-3/5*e)
    (∫ t in (0:ℝ)..1, p t) + (∫ t in 2-3/5*e..2, p t) +
      e * (((∫ t in (0:ℝ)..2, T.earn false t) - 2) +
        y * ((∫ t in (0:ℝ)..1, T.earn true t) - 3/5)) ≤
        2*V.val (interval e)*(M.map (fun P => P.expanded he hs)).value false s := by
  let y := p (2-3/5*e)
  let q := T.payoff e 1 0
  let f (t : ℝ) := M.value false (s-digit t) * q t
  let c := 1+3/5*e
  have hc : 1 ≤ c := by unfold c; linarith
  have hd : c ≤ 1+e := by unfold c; linarith
  have adj := M.mixed_int T hs s
  have hq := T.loc e 1 0
  have hi (z : ℝ) : Mesh.LocalInt (fun t => p (z-t)) :=
    fun _ _ => (show Monotone (fun x => p (z-x)) from fun _ _ h => hp (by linarith)).intervalIntegrable
  have ha : (∫ t in (0:ℝ)..1, p t) + e*((∫ t in (0:ℝ)..2, T.earn false t)-2) ≤
      ∫ t in (0:ℝ)..1, f t := by
    have hh : (∫ t in (0:ℝ)..1, p (1-t) + T.payoff e 1 0 t - 1) ≤ ∫ t in (0:ℝ)..1, f t := by
      apply integral_mono_on_of_le_Ioo zero_le_one
        (((hi 1 _ _).add (hq _ _)).sub intervalIntegrable_const) (adj _ _)
      intro t ht
      unfold digit
      rw [ite_eq_left ht.2]
      apply le_trans _ (mul_le_mul_of_nonneg_right (h _) (T.payoff_unit hs t).1)
      nlinarith [(hu (1-t)).2,(T.payoff_unit hs t).2]
    rw [intervalIntegral.integral_sub ((hi 1 _ _).add (hq _ _)) intervalIntegrable_const,
      intervalIntegral.integral_add (hi 1 _ _) (hq _ _),integral_comp_sub_left,sub_self,sub_zero,
      T.first_payment he hs,intervalIntegral.integral_const,smul_eq_mul] at hh
    unfold f q at *
    linarith
  have hb : (∫ t in 2-3/5*e..2, p t) +
      y*(e*(∫ t in (0:ℝ)..1, T.earn true t)-3/5*e) ≤ ∫ t in (1:ℝ)..1+e, f t := by
    have hlo : (∫ t in (1:ℝ)..c, p (3-t) - y) + (∫ t in (1:ℝ)..c, y*q t) ≤ ∫ t in (1:ℝ)..c, f t := by
      rw [← intervalIntegral.integral_add ((hi 3 _ _).sub intervalIntegrable_const) ((hq _ _).const_mul y)]
      apply integral_mono_on_of_le_Ioo hc
        (((hi 3 _ _).sub intervalIntegrable_const).add ((hq _ _).const_mul _)) (adj _ _)
      intro t ht
      unfold digit
      rw [ite_eq_right (not_lt.mpr ht.1.le)]
      apply le_trans _ (mul_le_mul_of_nonneg_right (h _) (T.payoff_unit hs t).1)
      have hyt : p (3-t) ≤ y := hp (by unfold c at ht; linarith [ht.2])
      nlinarith [(T.payoff_unit hs t).2]
    have hhi : (∫ t in c..1+e, y*q t) ≤ ∫ t in c..1+e, f t := by
      apply integral_mono_on_of_le_Ioo hd ((hq _ _).const_mul _) (adj _ _)
      intro t ht
      unfold digit
      rw [ite_eq_right (not_lt.mpr (hc.trans ht.1.le))]
      exact mul_le_mul_of_nonneg_right ((hp (by unfold c at ht; linarith [ht.1])).trans
        (h (3-t))) (T.payoff_unit hs t).1
    have hh := add_le_add hlo hhi
    rw [add_assoc,integral_add_adjacent_intervals ((hq _ _).const_mul y) ((hq _ _).const_mul y),
      integral_add_adjacent_intervals (adj _ _) (adj _ _),
      intervalIntegral.integral_sub (hi 3 _ _) intervalIntegrable_const,integral_comp_sub_left,
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
      show (3:ℝ)-c=2-3/5*e by unfold c; ring,show (3:ℝ)-1=2 by norm_num] at hh
    rw [T.final_payment he hs] at hh
    unfold c at hh
    linarith
  apply le_trans _ (M.avg_expanded T he hs s)
  rw [← integral_add_adjacent_intervals (adj _ 1) (adj _ _)]
  change _ ≤ (∫ t in (0:ℝ)..1, f t) + ∫ t in (1:ℝ)..1+e, f t
  unfold y at *
  linarith

theorem expanded_payment :
    (∫ t in (0:ℝ)..1, p t) +
      max 0 ((∫ t in 2-3/5*e..2, p t) + e*(saved V - 3/5)) ≤
        2*V.val (interval e)*(M.map (fun P => P.expanded he hs)).value false s := by
  rw [max_def]
  have hr := M.avg_regular he hs false s
  simp only [Bool.false_eq_true,ite_false,flip] at hr
  have h₀ := (integral_mono_on_of_le_Ioo zero_le_one hp.intervalIntegrable
    (M.local_int false s 0 1) (fun t _ => h t)).trans hr
  split
  · let a := (∫ t in (0:ℝ)..1, p t) + (∫ t in 2-3/5*e..2, p t)
    let u := 2*V.val (interval e)*(M.map (fun P => P.expanded he hs)).value false s
    let y := p (2-3/5*e)
    have hc : a + e*(saved V-3/5) ≤ u := by
      rw [← le_sub_iff_add_le',← le_div_iff₀' he,sub_le_iff_le_add]
      unfold saved
      refine csSup_le ⟨0,Or.inl rfl⟩ ?_
      rintro _ (rfl|⟨R,rfl⟩)
      · have hb : (∫ t in 2-3/5*e..2, p t) ≤ 3/5*e := by
          have ha := integral_mono_on_of_le_Ioo (μ := volume) (show 2-3/5*e ≤ 2 by linarith)
            hp.intervalIntegrable intervalIntegrable_const (fun t _ => (hu t).2)
          rw [intervalIntegral.integral_const,smul_eq_mul] at ha
          linarith
        rw [← sub_le_iff_le_add,le_div_iff₀' he]
        unfold a u
        linarith
      have hm := R.mean_mono (outer_bound he hs hp hu h)
      simp only [Mix.mean_add,Mix.mean_mul,Mix.mean_sub,Mix.mean_const] at hm
      change a + e * (R.gross false - 2 + y*(R.gross true-3/5)) ≤ u at hm
      have hy : y ∈ Icc (0:ℝ) 1 := hu _
      have ht : R.cap-3/5 ≤ R.gross false-2 + y*(R.gross true-3/5) := by
        unfold Mix.cap
        rcases le_total (3/5) (R.gross true) with hh|hh
        · rw [min_eq_left hh]
          nlinarith [hy.1]
        rw [min_eq_right hh]
        nlinarith [hy.2]
      rw [← sub_le_iff_le_add,le_div_iff₀' he]
      linarith [mul_le_mul_of_nonneg_left ht he.le]
    unfold a u at hc
    linarith
  simpa only [add_zero] using h₀

end
end
end Shannon.Probe
