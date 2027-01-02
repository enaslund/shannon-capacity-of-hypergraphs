module

public import Corners.Coding.Entropy
public import Corners.Coding.Trial

/-! # Discrete laws for many coprime moduli -/

public section
noncomputable section
namespace Corners.Coding
open Real Finset Filter
open scoped Classical

variable {I : Type} {P : I → ℝ} {p m : ℕ} {W : Axis → I → ℤ}

lemma score_trial (ht : Balanced W) (hi : Function.Injective (triple W))
    {w v : Axis → I → ℝ} (hw : ∀ l, Cost (reduce p W l) (reduce m W l) (w l))
    (hv : ∀ l, Cost (context (reduce p W) (reduce m W) l) (W l) (v l)) (s : Finset I) :
    ∃ t : Trial p m, t.value = ∑ i ∈ s, score w v i := by
  rw [← sum_attach]
  refine ⟨⟨↥s,fun l i => W l i,fun i => ht i,fun _ _ e => Subtype.ext (hi e),
    fun l i => w l i,fun l i => v l i,fun l => (hw l).pre Subtype.val (fun _ _ e => e),
    fun l => (hv l).pre Subtype.val (fun _ _ e => e),fun i => score w v i,?_⟩,rfl⟩
  intro i
  have h := prod_nonneg (s := univ) fun l _ => mul_nonneg ((hw l).1 i) ((hv l).1 i)
  rw [score,← rpow_mul_natCast h,
    show (2/3:ℝ)*(↑(3:ℕ)) = ((2:ℕ):ℝ) by norm_num,rpow_natCast]

lemma crt (hc : p.Coprime m) (x y : ℤ) :
    (x : ZMod (p*m)) = y ↔ (x : ZMod p) = y ∧ (x : ZMod m) = y := by
  rw [← (ZMod.chineseRemainder hc).injective.eq_iff,map_intCast,map_intCast,Prod.ext_iff]
  rfl

lemma marginal_sum {U : Type} (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * log (P i))) (X : I → U) :
    HasSum (fun i => -P i * log (atomMass P X (X i))) (condEntropy P X (fun _ => ())) := by
  have h := conditional_sum hn hs he (fun _ => ()) X
  simpa [conditional,atomMass,hs.tsum_eq] using h

lemma residue_sum (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * log (P i))) (hc : p.Coprime m) (l : Axis) :
    let X := reduce p W l
    let A := reduce m W l
    let U := reduce (p*m) W l
    HasSum (fun i => -P i * log (conditional P A X i))
      (condEntropy P U (fun _ => ()) - condEntropy P X (fun _ => ())) := by
  intro X A U
  refine ((marginal_sum hn hs he U).sub (marginal_sum hn hs he X)).congr ?_
  intro s; refine sum_congr rfl ?_; intro i _
  have e : atomMass P (fun j => (X j,A j)) (X i,A i) = atomMass P U (U i) := by
    simp only [atomMass,Prod.mk.injEq,X,A,U,reduce,crt hc]
  rcases (hn i).eq_or_lt with h|h
  · simp [← h]
  dsimp only
  rw [conditional,e,log_div (h.trans_le (atom_ge hn hs.summable U i)).ne'
    (h.trans_le (atom_ge hn hs.summable X i)).ne',mul_sub]

lemma of_law (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * log (P i))) (hc : p.Coprime m)
    (ht : Balanced W) (hi : Function.Injective (triple W))
    {b : ℝ} (hb : b < residueRate p m P W) :
    ∃ t : Trial p m, exp b ≤ t.value := by
  let X := reduce p W
  let A := reduce m W
  let U := reduce (p*m) W
  let Y (l : Axis) (i : I) := (U l i, A (l+1) i)
  let w l := conditional P (A l) (X l)
  let v l := conditional P (W l) (Y l)
  have cw (l) : Cost (X l) (A l) (w l) := conditional_cost hn hs.summable _ _
  have cv (l) : Cost (context X A l) (W l) (v l) := by
    apply (conditional_cost hn hs.summable (Y l) (W l)).pre id
    intro i j e
    have a := congrArg Prod.snd e
    exact Prod.ext ((crt hc _ _).mpr ⟨congrArg Prod.fst e,congrFun a l⟩) (congrFun a _)
  by_contra! h
  have r : residueRate p m P W ≤ log (exp b) := by
    refine entropy_bound hn hs he (exp_pos b)
      (fun l => conditional_ge hn hs (X l) (A l)) (fun l => conditional_ge hn hs (Y l) (W l))
      (fun l => residue_sum (W := W) hn hs he hc l)
      (fun l => conditional_sum hn hs he (Y l) (W l)) ?_
    intro s
    obtain ⟨t,e⟩ := score_trial ht hi cw cv s
    rw [← e]
    exact (h t).le
  rw [log_exp] at r
  exact hb.not_ge r

/-- No symmetry hypothesis is needed for the mean of the three costs. -/
theorem moduli (hp : 0 < p) (P : ℕ → I → ℝ) (W : ℕ → Axis → I → ℤ)
    (h : ∀ᶠ m in primes, (∀ i, 0 ≤ P m i) ∧ HasSum (P m) 1 ∧
      Summable (fun i => -P m i * log (P m i)) ∧ Balanced (W m) ∧
      Function.Injective (triple (W m))) :
    liminf (fun m => residueRate p m (P m) (W m)) primes ≤ log (theta p) := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [liminf_eq]
  refine Real.sSup_le ?_ (log_nonneg (one_le_theta p))
  intro a ha
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  rw [le_log_iff_exp_le (theta_pos p)]
  apply of_trials
  replace h := eventually_inf_principal.mp (h.and ha)
  filter_upwards [eventually_gt_atTop p,h] with m hm h hmp
  obtain ⟨⟨hn,hs,he,ht,hi⟩,hr⟩ := h hmp
  exact of_law hn hs he (hmp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hm)).symm
    ht hi (hb.trans_le hr)

end Corners.Coding
