module

public import Shannon.CrossFiber
public import Shannon.CrossMass

@[expose] public section

/-!
# The two-exception estimate after averaging
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false


open Twin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {V : Global cap} {a : Fin 3} {j k n r : ℕ}


variable (u : Axial.Contact V) {η κ : ℝ} {D R : ℕ → ℝ} {w : Word ι → ℝ}

lemma shadow.both {E : Type} [AddCommGroup E] [Module F E] [Finite E] {X : Flag E}
    (h : 6+r ≤ Module.finrank F X.1) (hn : r+1 < n) :
    (𝔼 A : Draw E n, ind (shadow r (read A) X)) ≤ 127/4096 := by
  induction r generalizing X n with
  | zero =>
    let f (a : Form E) := ind (¬hit a X.1)
    have p : (𝔼 a, f a) ≤ 1/64 := by
      unfold f
      rw [prob_miss (rfl : Module.finrank F X.1 = _)]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (by norm_num : (64:ℝ) ≤ 2^6) (pow_le_pow_right₀ (by norm_num) h))
    have e (a b : Form E) : ind (¬hit a X.1 ∨ ¬hit b X.1) =
        f a + f b - f a * f b := by
      by_cases i : hit a X.1 <;> by_cases j : hit b X.1 <;> norm_num [f,ind,i,j]
    simp only [shadow]
    rw [mean_two hn (fun a b => ind (¬hit a X.1 ∨ ¬hit b X.1))]
    simp only [e,Finset.expect_sub_distrib,Finset.expect_add_distrib,Fintype.expect_const,
      ← Finset.mul_expect,← Finset.expect_mul]
    nlinarith only [p,sq_nonneg ((𝔼 a, f a)-1/64)]
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => ind (shadow (r+1) A X)),
      ← Fintype.expect_const (ι := Form E) (127/4096:ℝ)]
    apply mean_le
    intro a
    refine ih (X := cut a X) ?_ (by omega : r+1 < n)
    change 6+r ≤ Module.finrank F (X.1 ⊓ a.ker : Space E)
    by_cases p : hit a X.1
    · obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank F X.1 ≠ 0 from by omega)
      rw [rank_cut p (show Module.finrank F X.1 = d+1 from e)]
      omega
    rw [inf_eq_left.mpr (miss p)]
    omega

def base := 3969/4096+u.y*(127/4096)
def extra (η κ : ℝ) := κ*η*u.y*(961/65536)

lemma saved (hw : ∀ i, 0 ≤ w i) (a : Fin 3) (hn : Fintype.card ι+6 ≤ n) :
    base u*(∑ i ∈ byRes binary a, w i) ≤
      𝔼 A : Draw (Ambient ι 4) n, ∑ i ∈ byRes binary a, binaryPay u w (read A) i := by
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e := shadow.both (X := chart 4 i) (r := (down i).val) (by rw [chart_rank]; unfold down; dsimp; omega)
    (show (down i).val+1 < n by have := (down i).isLt; omega)
  simp only [binaryPay,Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect]
  have f := mul_le_mul_of_nonneg_left e (mul_nonneg (sub_nonneg.mpr u.y_le) (hw i))
  unfold base
  norm_num at f
  linarith only [f]

lemma received (hw : ∀ i, 0 ≤ w i) (a : Fin 3) (hn : Fintype.card ι+6 ≤ n) :
    961/65536*(∑ i ∈ byRes twice a, w i) ≤
      𝔼 A : Draw (Ambient ι 4) n, ∑ i ∈ byRes twice a, extraPay w (read A) i := by
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have p : twice i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have e := firm.prob (X := chart 4 i) (r := rank i) (nested _ _)
    (by rw [chart_rank,rank]; omega) (up_rank p 4)
    (show rank i+1 < n by unfold rank; have := Finset.card_le_univ (ones i); omega)
  simp only [extraPay,← Finset.mul_expect]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left e (hw i)

def uncut := 15/16+1/16*u.x

def Minimum (V : Global cap) (D R : ℕ → ℝ) :=
  ∀ k, 17/64 ≤ Twin.ordinary V D R k

lemma adjusted (hw : ∀ x, 0 ≤ w x) (m : Minimum V D R) (a : Fin 3)
    (hn : Fintype.card ι+6 ≤ n) :
    (∑ i ∈ byRes single a, Twin.earned V D R w i)*uncut u +
        marksRate V * (∑ i ∈ byRes binary a, w i)*u.x +
    (𝔼 A : Draw (Ambient ι 4) n, ∑ x ∈ byRes single a,
      (1-u.x)*w x*ind (delay (read A) x)) ≤
    ∑ i ∈ byRes single a, Twin.earned V D R (safe u w) i +
        marksRate V * (∑ i ∈ byRes binary a, safe u w i) := by
  have eq : ∑ i ∈ byRes binary a, safe u w i = u.x * (∑ i ∈ byRes binary a, w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    exact ite_eq_right (fun h => clash (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2 h)
  rw [eq,← mul_assoc, mul_right_comm (marksRate V) u.x _,add_right_comm,
    Finset.expect_sum_comm,Finset.sum_mul,← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) le_rfl
  have p : single i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  rw [← Finset.mul_expect]
  have v := sub_nonneg.mpr u.x_le
  have e := mul_le_mul_of_nonneg_left (delay_prob p hn) (mul_nonneg v (hw i))
  have l := mul_nonneg (sub_nonneg.mpr (m (outsideSize ι (ones i).card))) (mul_nonneg v (hw i))
  simp only [Twin.earned,safe,p,↓reduceIte,uncut,capture]
  linarith only [e,l]

def targets (η κ : ℝ) (D R : ℕ → ℝ) (w : Word ι → ℝ) (a : Fin 3) : Fin 2 → ℝ :=
  ![(∑ i ∈ byRes single a, Twin.earned V D R w i)*uncut u +
      marksRate V * (∑ i ∈ byRes binary a, w i)*u.x,
    base u*(∑ i ∈ byRes binary a, w i) + extra u η κ*(∑ i ∈ byRes twice a, w i)]

lemma targets_pos (m : Minimum V D R) (hη : 0 ≤ η)
    (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (a : Fin 3) (i : Fin 2) :
    0 ≤ targets u η κ D R w a i := by
  fin_cases i
  · have hx := u.xp
    have hp := Twin.marks_nonneg V
    have po (x : Word ι) : 0 ≤ Twin.earned V D R w x := by
      refine mul_nonneg ?_ (hw _)
      exact le_trans (by norm_num) (m _)
    exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun x _ => po x) (by unfold uncut; positivity))
      (mul_nonneg (mul_nonneg hp (Finset.sum_nonneg fun x _ => hw x)) hx.le)
  have h := u.yp
  exact add_nonneg (mul_nonneg (by unfold base; positivity)
    (Finset.sum_nonneg fun x _ => hw x)) (mul_nonneg (by unfold extra; positivity)
      (Finset.sum_nonneg fun x _ => hw x))

lemma residue (m : Minimum V D R) (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k))
    (hη : 0 ≤ η) (B : RankBound V η) (hκ : 0 ≤ κ) (K : Factor V κ)
    (hw : ∀ i, 0 ≤ w i) (a : Fin 3) :
    ordered.price V (targets u η κ D R w a) ≤
      cost V (words ι) w (Finset.univ.filter fun x => res x = a) := by
  let n := Fintype.card ι+6
  let f (A : Draw (Ambient ι 4) n) := offer u η κ w a (read A)
  have p : ∀ i, targets u η κ D R w a i ≤ 𝔼 A, f A i := by
    intro i
    fin_cases i
    · change (∑ i ∈ byRes single a, Twin.earned V D R w i)*uncut u +
          marksRate V * (∑ i ∈ byRes binary a, w i)*u.x ≤
        𝔼 A : Draw (Ambient ι 4) n, doubled u w a (read A)
      have low : ∑ i ∈ byRes single a, Twin.earned V D R (safe u w) i +
          marksRate V * (∑ i ∈ byRes binary a, safe u w i) ≤
          𝔼 A : Draw (Ambient ι 4) n, ∑ l : Slot ι, Twin.reward V (shield u w (read A)) a (read A) l.val := by
        rw [← flags_mass,← marks_mass,Finset.mul_sum,← Finset.sum_add_distrib,Finset.expect_sum_comm]
        exact Finset.sum_le_sum fun l _ =>
          (Twin.flag_term H (safe_pos u hw) (by unfold n; omega)).trans (reward_safe u hw le_rfl)
      have v := (adjusted u hw m a (le_rfl : n ≤ n)).trans (low.trans
        (mean_le fun _ => doubled_bound u hw))
      rw [Finset.expect_add_distrib] at v
      exact le_of_add_le_add_right v
    change base u*(∑ i ∈ byRes binary a, w i) + extra u η κ*(∑ i ∈ byRes twice a, w i) ≤
        𝔼 A : Draw (Ambient ι 4) n, sumPay u η κ w a (read A)
    simp only [sumPay,Finset.expect_add_distrib,← Finset.mul_expect,extra,mul_assoc (κ*η*u.y)]
    exact add_le_add (saved u hw a le_rfl) (mul_le_mul_of_nonneg_left (received hw a le_rfl)
      (mul_nonneg (mul_nonneg hκ hη) u.yp.le))
  have hf (A i) : 0 ≤ f A i := offer_pos u hη hκ hw _
  refine (ordered.mono V (fun i => mean_nonneg _ fun A => hf A i) p).trans ?_
  exact (price_mean V ordered f hf).trans
    ((mean_le fun A => offer_price u hη B hκ K hw a (read A)).trans (Fintype.expect_const _).le)

theorem total (m : Minimum V D R) (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k))
    (hη : 0 ≤ η) (B : RankBound V η) (hκ : 0 ≤ κ) (K : Factor V κ) (hw : ∀ i, 0 ≤ w i) :
    capacity C3 / 3 * S V
      ((∑ i ∈ Finset.univ.filter single, Twin.earned V D R w i)*uncut u +
        marksRate V * (∑ i ∈ Finset.univ.filter binary, w i)*u.x)
      (base u*(∑ i ∈ Finset.univ.filter binary, w i) +
        extra u η κ*(∑ i ∈ Finset.univ.filter twice, w i)) ≤
    (words ι).price V w := by
  let f := targets u η κ D R w
  let v (a : Fin 3) := ordered.price V (f a)
  have c : 0 ≤ capacity C3 / 3 :=
    div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num)
  have hs := price_sum V ordered Finset.univ f (targets_pos u m hη hκ hw)
  have eq : (fun i => ∑ a, f a i) =
      ![(∑ i ∈ Finset.univ.filter single, Twin.earned V D R w i)*uncut u +
          marksRate V * (∑ i ∈ Finset.univ.filter binary, w i)*u.x,
        base u*(∑ i ∈ Finset.univ.filter binary, w i) +
          extra u η κ*(∑ i ∈ Finset.univ.filter twice, w i)] := by
    funext i
    fin_cases i <;> simp [f,targets,byRes,Finset.sum_add_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_fiberwise]
  rw [eq] at hs
  refine (mul_le_mul_of_nonneg_left hs c).trans ((average V v
    (fun _ => ordered.nonneg V _)).trans ?_)
  rw [← cost_univ V (words ι) w]
  refine quotient V _ _ ternary _ (fun a => Finset.univ.filter fun x => res x = a) v hw
    (fun _ => Finset.subset_univ _) ?_ (residue u m H hη B hκ K hw)
  intro i k l x y z hx hy hz e
  rw [← (Finset.mem_filter.mp hx).2,← (Finset.mem_filter.mp hy).2,← (Finset.mem_filter.mp hz).2]
  exact residue_line e

theorem constant (m : Minimum V D R) (H : ∀ k, Inputs (Ambient (Fin (n+1)) 4) V k (D k) (R k))
    (hη : 0 ≤ η) (B : RankBound V η) (hκ : 0 ≤ κ) (hp : Factor V κ) {t : ℝ} (ht : 0 ≤ t) :
    capacity C3 / 3 * S V
      (bin n (Twin.ordinary V D R)*((n+1:ℕ)*t)*uncut u+marksRate V*u.x)
      (base u + extra u η κ*(n*(n+1:ℝ)/2*t^2)) ≤ K V (1/2) (1/2) t ^ (n+1) := by
  let ρ := fun _ : Fin (n+1) => t
  have hw (x) : 0 ≤ mass ρ x := Finset.prod_nonneg fun i _ => digit_nonneg ht _
  have p := total u m H hη B hκ hp hw
  have e : ∑ x ∈ Finset.univ.filter single, Twin.earned V D R (mass ρ) x =
      piece ρ single (Twin.ordinary V D R) := by
    exact Finset.sum_congr rfl fun x hx => by rw [Twin.earned,size_eq (Finset.mem_filter.mp hx).2]
  rw [e,tip_mass,binary_sum,mul_one,mul_one,twice_mass] at p
  have m := p.trans (Layer.product V _ ρ (fun _ => ht))
  simpa only [ρ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.prod_const] using m

end Shannon.Layer.Active.Chain.Cross
