module

public import Shannon.CrossBoard

@[expose] public section

/-!
# Costs of an early stop

After a missed upper space the rows at the end of the prefix are
still random on a space of one dimension more than usual. We only
charge an early stop if one of the two final rows also vanishes.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial Twin
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] {A : Rows E} {X : Flag E}
  {j k n r : ℕ}

def early : ℕ → Test E
  | 0, _, _ => False
  | r+1, A, X => missed (A 0) X ∨ early r (next A) (cut (A 0) X)

def residual : ℕ → Rows E → Flag E → Space E
  | 0, _, X => X.2
  | r+1, A, X => residual r (next A) (cut (A 0) X)

lemma shadow_iff :
    shadow r A (upper X) ↔
      ¬hit (A r) (residual r A X) ∨ ¬hit (A (r+1)) (residual r A X) := by
  induction r generalizing A X with
  | zero => rfl
  | succ r ih => exact ih (A := next A) (X := cut (A 0) X)

lemma active_last {P : Test E} (hp : ∀ A X, P A X → hit (A j) X.2)
    (q : route (late P) r A X) :
    early r A X ∨ hit (A (r+1+j)) (residual (r+1) A X) := by
  induction r generalizing A X with
  | zero =>
    rw [Nat.add_comm 1]
    exact .inr (hp (next A) _ q)
  | succ r ih =>
    rw [route] at q
    rw [early]
    rcases q with h|h
    · exact .inl (.inl h)
    have p := ih (A := next A) (X := cut (A 0) X) h.2
    rw [Nat.add_right_comm (r+1) 1 j]
    exact p.imp_left Or.inr

lemma residual_eq {B : Rows E} (h : ∀ i < r, A i = B i) :
    residual r A X = residual r B X := by
  induction r generalizing A B X with
  | zero => rfl
  | succ r ih =>
    rw [residual,residual,h 0 (by omega)]
    exact ih (A := next A) (B := next B) (fun i hi => h (i+1) (by omega))

variable [Finite E]

lemma residual_rank (h : k+r ≤ Module.finrank F X.2) :
    k ≤ Module.finrank F (residual r A X) := by
  induction r generalizing A X with
  | zero => simpa [residual] using h
  | succ r ih =>
    apply ih (A := next A) (X := cut (A 0) X)
    change k+r ≤ Module.finrank F (X.2 ⊓ (A 0).ker : Space E)
    by_cases p : hit (A 0) X.2
    · obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank F X.2 ≠ 0 from by omega)
      rw [rank_cut p (show Module.finrank F X.2 = i+1 from e)]
      omega
    rw [inf_eq_left.mpr (miss p)]
    omega

lemma early_bound (h : 6+r ≤ Module.finrank F X.2) (hn : r+2 < n) :
    (𝔼 A : Draw E n, ind (early r (read A) X ∧ shadow (r+1) (read A) (upper X))) ≤
      (1/64 - 1/2^(6+r)) / 32 := by
  induction r generalizing X n with
  | zero => norm_num [early,ind]
  | succ r ih =>
    obtain _|n := n
    · omega
    let d : ℝ := (1/64 - 1/2^(6+r)) / 32
    have hd : 0 ≤ d := by
      have p : (64:ℝ) ≤ 2^(6+r) :=
        le_trans (by norm_num : (64:ℝ) ≤ 2^6) (pow_le_pow_right₀ (by norm_num) (by omega))
      unfold d
      exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) p)) (by norm_num)
    rw [first_row n (fun A => ind (early (r+1) A X ∧ shadow (r+1+1) A (upper X)))]
    refine le_trans (b := 𝔼 a : Form E, (d + 1/32 * ind (¬hit a X.2))) ?_ ?_
    · refine mean_le fun a => ?_
      change (𝔼 A : Draw E n, ind ((¬hit a X.2 ∨ early r (read A) (cut a X)) ∧
        shadow (r+1) (read A) (upper (cut a X)))) ≤ _
      by_cases p : hit a X.2
      · obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank F X.2 ≠ 0 from by omega)
        have t : 6+r ≤ Module.finrank F (cut a X).2 := by
          change 6+r ≤ Module.finrank F (X.2 ⊓ a.ker : Space E)
          rw [rank_cut p (show Module.finrank F X.2 = i+1 from e)]
          omega
        rw [show ind (¬hit a X.2) = 0 by simp [ind,p],mul_zero,add_zero]
        simp only [p,not_true_eq_false,false_or]
        exact ih t (by omega : r+2 < n)
      have t : 6+(r+1) ≤ Module.finrank F (cut a X).2 := by
        change _ ≤ Module.finrank F (X.2 ⊓ a.ker : Space E)
        rwa [inf_eq_left.mpr (miss p)]
      have e := shadow.prob (X := upper (cut a X)) t (by omega : (r+1)+1 < n)
      rw [show ind (¬hit a X.2) = 1 by simp [ind,p]]
      simp only [p,not_false_eq_true,true_or,true_and]
      exact e.trans (by linarith)
    · rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect,
        prob_miss (rfl : Module.finrank F X.2 = _)]
      have e := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(6+(r+1)))
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
      unfold d
      rw [← Nat.add_assoc,pow_succ] at e ⊢
      rw [← div_div] at e ⊢
      linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {z : Word ι}
attribute [local instance high] choiceEq

def delay (A : Rows (Ambient ι j)) (z : Word ι) :=
  shadow (up z).val A (upper (chart j z)) ∨
    (early ((up z).val+2) A (chart j z) ∧ shadow ((up z).val+3) A (upper (chart j z)))

lemma upper_dim (p : single z) : Module.finrank F (chart 4 z).2 = 8+(up z).val := by
  obtain ⟨i,hi⟩ := pad_single 4 p
  have d := (dims hi rfl).2.2
  rw [pad_rank] at d
  change Module.finrank F (flag (pad 4 z)).2 = _
  rw [flag_eq hi,d]
  simp only [up]
  omega

lemma delay_prob (p : single z) (h : Fintype.card ι+6 ≤ n) :
    (𝔼 A : Draw (Ambient ι 4) n, ind (delay (read A) z)) ≤ 17/2048 := by
  have dim := upper_dim p
  have b := (up z).isLt
  have e := shadow.prob (X := upper (chart 4 z)) dim.ge (show (up z).val+1 < n by omega)
  have f := early_bound (X := chart 4 z) (r := (up z).val+2)
    (by omega) (show (up z).val+2+2 < n by omega)
  have t := add_le_add e f
  rw [← Finset.expect_add_distrib] at t
  refine (mean_le ?_).trans (t.trans ?_)
  · intro X
    unfold delay ind
    split_ifs <;> norm_num; tauto
  · linarith [show (0:ℝ) ≤ 1/2^(6+((up z).val+2)) by positivity]

end Shannon.Layer.Active.Chain.Cross
