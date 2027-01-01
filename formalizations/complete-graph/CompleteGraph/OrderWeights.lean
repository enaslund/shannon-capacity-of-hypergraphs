module

public import CompleteGraph.Direct
public import CompleteGraph.Ordered

@[expose] public section

/-!
# Comparing vertex weights in a common valuation

Normalize the ordered value to one. Inserting a letter of weight w
increases that value by at least S(1,w)−1. The sum of the increases
therefore bounds the arithmetic mean of the binary factors that
occur in the singleton construction for K.
-/

noncomputable section
namespace Shannon.Complete
open Tensor Target Signed Finset Real
open scoped NNReal

variable {n : ℕ}

/-- The order of the weights can affect the ordered problem. -/
def oWeighted (w : Fin n → ℝ) := massCapacity (O n) w

namespace Compare

def chain (n : ℕ) : Model (Fin n) := ⟨O n,O_diag⟩
def full (n : ℕ) : Model (Fin n) := ⟨K n,diag⟩

variable {T : Graph} (V : Global T)

def init (w : Fin (n+1) → ℝ) (i : Fin n) := w i.castSucc

private def extend (n : ℕ) : Fin n ⊕ Unit → Fin (n+1)
  | .inl i => i.castSucc
  | .inr _ => Fin.last n

private def join (w : Fin (n+1) → ℝ) (hp : ∃ i, 0 < init w i)
    (hl : 0 < w (Fin.last n)) (h : ∃ i, 0 < w i) :
    Weighted.Reading (pair true ((chain n).graph (init w) hp)
      (Binary.atom _ hl)).val ((chain (n+1)).graph w h).val where
  word := extend n
  projects := by
    change ∀ x y z : Fin n ⊕ Unit, O (n+1) (extend n x) (extend n y) (extend n z) → _
    have no (i : Fin n) : ¬Fin.last n < i.castSucc := (Fin.castSucc_lt_last i).not_gt
    have ne (i : Fin n) : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    rintro (x|x) (y|y) (z|z) <;>
      simp [extend,O,pair,chain,Model.graph,Binary.atom,Weighted.atom,Weighted.pair,
        no,ne,Fin.castSucc_lt_last]
  weights := by rintro (_|_) <;> rfl

theorem order (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    S V ((chain n).price V (init w)) (w (Fin.last n)) ≤ (chain (n+1)).price V w := by
  have upper := ordered.upper V (w := ![(chain n).price V (init w),w (Fin.last n)])
    (by intro i; fin_cases i; exact Model.nonneg _ _ _; exact hw _)
  change S V _ _ ≤ _ at upper
  rw [Fin.sum_univ_two] at upper
  by_cases hp : ∃ i, 0 < init w i
  · have h : ∃ i, 0 < w i := ⟨hp.choose.castSucc,hp.choose_spec⟩
    rw [Model.eq _ V hp,Model.eq _ V h]
    by_cases hl : 0 < w (Fin.last n)
    · refine le_trans (s_pair V (V.pos _) hl le_rfl ?_) (V.transport _ _ (join w hp hl h))
      rw [Binary.atom_price]
    · have sub : Weighted.Reading ((chain n).graph (init w) hp).val
          ((chain (n+1)).graph w h).val := by
        refine ⟨Fin.castSucc,?_,fun _ => rfl⟩
        intro x y z
        change Fin n at x y z
        change O (n+1) x.castSucc y.castSucc z.castSucc → O n x y z
        simp [O]
      refine le_trans ?_ (V.transport _ _ sub)
      rw [Model.eq _ V hp] at upper
      exact upper.trans (add_le_of_nonpos_right (not_lt.mp hl))
  · have e : (chain n).price V (init w) = 0 := by simp [Model.price,hp]
    refine upper.trans (le_trans ?_ ((chain _).lower V w (Fin.last n)))
    change (chain n).price V (init w) + w _ ≤ _
    rw [e,zero_add]

theorem diminishing {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hax : a ≤ x) :
    S V x b - x ≤ S V a b - a := by
  have u : S V (x-a) 0 ≤ x-a := by
    have m := ordered.upper V (w := ![x-a,0])
      (by intro i; fin_cases i; exact sub_nonneg.mpr hax; exact le_rfl)
    simpa [S,Fin.sum_univ_two] using m
  have h : S V x b ≤ S V a b + S V (x-a) 0 := by
    apply ordered.combine V
    · intro i; fin_cases i; exact ha; exact hb
    · intro i; fin_cases i; exact sub_nonneg.mpr hax; exact le_rfl
    · intro i; fin_cases i <;> simp
  linarith only [u,h]

theorem budget (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (h : (chain n).price V w ≤ 1) :
    ∑ i, (S V 1 (w i) - 1) ≤ (chain n).price V w := by
  induction n with
  | zero => simpa using (chain 0).nonneg V w
  | succ n ih =>
    have k := order V w hw
    have he := (s_left V _ _).trans k
    have hinit := ih (init w) (fun i => hw _) (he.trans h)
    have m := diminishing V ((chain _).nonneg _ _) (hw (Fin.last n)) (he.trans h)
    rw [Fin.sum_univ_castSucc]
    exact (add_le_add hinit m).trans (by linarith only [k])

/-- Products of binary coordinates with weights (1,wᵢ). -/
def bits (w : Fin n → ℝ) : Graph :=
  ⟨⟨Fin n → Fin 2,fun x y z => ∀ i, S2 (x i) (y i) (z i),
    fun x _ => ordered.diag _,fun x => ∏ i, if x i = 0 then 1 else (w i).toNNReal⟩,
    fun _ => 0,by simp⟩

private def single (a : ℝ) : Graph := ordered.graph ![1,a] ⟨0,one_pos⟩

private def split (w : Fin (n+1) → ℝ) :
    Weighted.Reading (bits w).val (product (single (w 0)) (bits (fun i => w i.succ))).val where
  word x := (x 0,fun i => x i.succ)
  projects x y z h i := Fin.cases h.1 (fun j => h.2 j) i
  weights x := by
    change (![1,w 0] (x 0)).toNNReal * (∏ i : Fin n,
      if x i.succ = 0 then 1 else (w i.succ).toNNReal) =
      ∏ i : Fin (n+1), if x i = 0 then 1 else (w i).toNNReal
    rw [Fin.prod_univ_succ]
    congr 1
    change Fin (n+1) → Fin 2 at x
    generalize x 0 = z
    fin_cases z <;> simp

theorem prod_bound (w : Fin n → ℝ) :
    V.val (bits w) ≤ ∏ i, S V 1 (w i) := by
  induction n with
  | zero =>
    refine (V.bounds _).2.trans ?_
    change (∑ x : Fin 0 → Fin 2, (((∏ i, if x i = 0 then 1 else (w i).toNNReal) : ℝ≥0) :
      ℝ)) ≤ _
    simp
  | succ n ih =>
    refine (V.transport _ _ (split w)).trans ?_
    rw [V.multiply (single _) (bits _) _ rfl,Fin.prod_univ_succ]
    have h : S V 1 (w 0) = V.val (single (w 0)) :=
      ordered.eq V (w := ![1,w 0]) ⟨0,one_pos⟩
    rw [h]
    exact mul_le_mul_of_nonneg_left (ih _) (V.pos _).le

private def units (w : Fin n → ℝ) (h : ∃ i, 0 < w i) :
    Weighted.Reading ((full n).graph w h).val (bits w).val where
  word := unitWord
  projects x y z t := unit_projects x y z t
  weights i := by
    change Fin n at i
    change (∏ j, if unitWord i j = 0 then 1 else (w j).toNNReal) = (w i).toNNReal
    rw [prod_eq_single i]
    · simp [unitWord]
    · intro j _ hj; simp [unitWord,hj]
    · simp

lemma amgm [NeZero n] (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∑ i, (a i-1) ≤ 1) : ∏ i, a i ≤ (1+1/(n:ℝ))^n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let c := 1+1/(n:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have aux (i) : log (a i) - log c ≤ a i/c - 1 := by
    rw [← log_div (ha i).ne' hc.ne']
    exact log_le_sub_one_of_pos (div_pos (ha i) hc)
  have e := sum_le_sum (s := univ) fun i _ => aux i
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div] at e
  rw [sum_sub_distrib] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h e
  have htot : (∑ i, a i) / c ≤ (n:ℝ) := by
    rw [div_le_iff₀ hc, show (n:ℝ)*c = n+1 by unfold c; field_simp]
    linarith only [h]
  change ∏ i, a i ≤ c^n
  rw [← log_le_log_iff (prod_pos fun i _ => ha i) (pow_pos hc _),
    log_prod (fun i _ => (ha i).ne'),log_pow]
  linarith only [e,htot]

theorem normalized [NeZero n] (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∃ i, 0 < w i) (hu : (chain n).price V w = 1) :
    (full n).price V w ≤ (1+1/(n:ℝ))^n := by
  rw [Model.eq _ _ h]
  exact (V.transport _ _ (units w h)).trans ((prod_bound V w).trans
    (amgm _ (fun i => one_pos.trans_le (s_left V _ _)) ((budget V w hw hu.le).trans_eq hu)))

theorem valuation [NeZero n] (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∃ i, 0 < w i) :
    (full n).price V w ≤ (1+1/(n:ℝ))^n * (chain n).price V w := by
  let P := (chain n).price V w
  have hp : 0 < P := h.choose_spec.trans_le ((chain n).lower V w h.choose)
  have ho : (chain n).price V (fun i => P⁻¹*w i) = 1 := by
    rw [Model.scale _ _ w (inv_pos.mpr hp).le]
    exact inv_mul_cancel₀ hp.ne'
  have sc := normalized V _ (fun i => mul_nonneg (inv_pos.mpr hp).le (hw i))
    ⟨h.choose,mul_pos (inv_pos.mpr hp) h.choose_spec⟩ ho
  rw [Model.scale _ _ w (inv_pos.mpr hp).le,inv_mul_eq_div,div_le_iff₀ hp] at sc
  exact sc

lemma exact_weight {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∃ i, 0 < w i) :
    oWeighted w = theta ((chain n).graph w h) := by
  rw [theta_eq_mass]
  change massCapacity (O n) w = massCapacity (O n) (fun i => ((w i).toNNReal : ℝ))
  simp_rw [Real.coe_toNNReal _ (hw _)]

lemma single_order [NeZero n] (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    oWeighted w ≤ kWeighted w ∧ kWeighted w ≤ (1+1/(n:ℝ))^n * oWeighted w := by
  by_cases h : ∃ i, 0 < w i
  · rw [weighted_eq h,exact_weight hw h]
    let X := (chain n).graph w h
    let Y := alphabet w h
    constructor
    · let W := (global_exists Y).some
      refine (theta_le W X).trans (W.transport X Y ?_)
      exact ⟨id,fun x y z k => K_to_O k,fun _ => rfl⟩
    · let W := (global_exists X).some
      have g := valuation W w hw h
      rw [Model.eq _ W h,Model.eq _ W h] at g
      exact (theta_le W Y).trans g
  · have e : w = fun _ => 0 := funext fun i =>
      le_antisymm (not_lt.mp (fun hi => h ⟨i,hi⟩)) (hw i)
    rw [weighted_zero h,oWeighted,e,mass_zero,mul_zero]
    exact ⟨le_rfl,le_rfl⟩

end Compare

theorem oWeighted_one (n : ℕ) [NeZero n] : oWeighted (fun _ : Fin n => 1) = o n := by
  have h : ∃ _ : Fin n, (0:ℝ) < 1 := ⟨0,one_pos⟩
  rw [Compare.exact_weight (fun _ => zero_le_one) h]
  exact (global_exists ((Compare.chain n).graph _ h)).some.exact_unweighted
    (fun _ => by simp [Model.graph])

/-- Arbitrary orders on the two sides give the max/min comparison. -/
theorem ordered_comparison (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (σ τ : Equiv.Perm (Fin n)) :
    oWeighted (w ∘ σ) ≤ kWeighted w ∧
    kWeighted w ≤ (1+1/(n:ℝ))^n * oWeighted (w ∘ τ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h (permute : Equiv.Perm (Fin n)) := Compare.single_order (w ∘ permute) fun i => hw _
  exact ⟨(h σ).1.trans_eq (weighted_perm w σ),
    (weighted_perm w τ).symm.le.trans (h τ).2⟩

end Shannon.Complete
