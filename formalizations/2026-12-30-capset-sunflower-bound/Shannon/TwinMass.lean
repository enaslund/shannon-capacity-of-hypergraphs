module

public import Shannon.TwinPool
public import Shannon.ChainMass

@[expose] public section

/-!
# Expected mass retained by the two-row test
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {a : Fin 3} {A : Rows (Ambient ι j)} {l : Slot ι}

variable {w' : Word ι → ℝ} {D R : ℕ → ℝ}

def ratio (r : ℕ) := 2 * dyad 6 * product 6 r
def limit := ratio 1

lemma ratio_low (r : ℕ) : 3969/131072 ≤ ratio r := by
  have e : (63/64:ℝ) * (1 - 1/64 + dyad (6+r)) ≤ product 6 r := by
    induction r with
    | zero => norm_num [product,dyad]
    | succ r ih =>
      have p := dyad_pos (6+r)
      have h : 0 ≤ 1-dyad (6+r+1) := sub_nonneg.mpr (dyad_le _)
      have l : dyad (6+r) ≤ 1/64 :=
        one_div_le_one_div_of_le (by norm_num) ((by norm_num : (64:ℝ) ≤ 2^6).trans
          (pow_le_pow_right₀ (by norm_num) (by omega)))
      rw [← Nat.add_assoc 6 r 1,product]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih h)
      rw [dyad_succ]
      linarith only [mul_le_mul_of_nonneg_right l p.le]
  unfold ratio
  rw [show dyad 6 = 1/64 by norm_num [dyad]]
  linarith only [e,dyad_pos (6+r)]

lemma ratio_high (r : ℕ) : ratio (r+1) ≤ ratio 1 := by
  have h (i : ℕ) : product 6 (i+1) ≤ product 6 i :=
    mul_le_of_le_one_left (product_nonneg _ _) (sub_le_self _ (dyad_pos _).le)
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    exact (mul_le_mul_of_nonneg_left (h (r+1))
      (mul_nonneg (by norm_num) (dyad_pos 6).le)).trans ih

def payout (V : Global cap) (j : ℕ) := rate V * ((1-dyad j)*(1-(dyad (j+1))^2))

structure Inputs (E : Type) [AddCommGroup E] [Module F E] [Finite E] (V : Global cap)
    (k : ℕ) (D R : ℝ) : Prop where
  basic : ∀ d, d ≤ 1 → Plan k 4 V (flagOne (E := E) d) (markOne d) D (payout V 4)
  both : Plan k 4 V (flagTwo (E := E)) markTwo R (payout V 3)

def ordinary (V : Global cap) (D R : ℕ → ℝ) (k : ℕ) :=
  3/4*gain V (D k) 4 + 1/4*gain V (R k) 4

def marksRate (V : Global cap) := (3969/131072)*(3/4*payout V 4+1/4*payout V 3)

def earned (V : Global cap) (D R : ℕ → ℝ) (w : Word ι → ℝ) (x : Word ι) :=
  ordinary V D R (outsideSize ι (ones x).card) * w x

lemma contribution {D p : ℝ} {P Q : Test (Ambient ι 4)}
    (H : Plan (outsideSize ι l.val) 4 V P Q D p)
    (hp : 0 ≤ p) (hw : ∀ i, 0 ≤ w' i) (hr : l.val+4 < n) :
    gain V D 4 * (∑ i ∈ flags a l.val, w' i) +
        p * (3969/131072) * (∑ i ∈ marks a l.val, w' i) ≤
      𝔼 A : Draw (Ambient ι 4) n, cost V (words ι) w' (group a (read A) l.val P Q) := by
  let k := outsideSize ι l.val
  have h := above ι 4 l.val a
  have f := mean le_rfl H h (scope ι 4 l.val a) hw hr
  have m := mass_mean w' (chart 4) (marks a l.val)
    (fun A : Draw (Ambient ι 4) n => eligible l.val (read A)) (p := ratio l.val)
    (fun _ hi => eligible_prob (j := 4) hr (h.dim hi))
  simp only [Finset.expect_sub_distrib,← Finset.mul_expect,m] at f
  rw [le_sub_iff_add_le] at f
  refine le_trans ?_ f
  rw [← mul_assoc p (ratio l.val)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (credit_le V H.pos _ _) (Finset.sum_nonneg fun i _ => hw i))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ratio_low _) hp)
        (Finset.sum_nonneg fun i _ => hw i))

lemma flag_term (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k))
    (hw : ∀ i, 0 ≤ w' i) (hr : l.val+4 < n) :
    ∑ i ∈ flags a l.val, earned V D R w' i +
        marksRate V * (∑ i ∈ marks a l.val, w' i) ≤
      𝔼 A : Draw (Ambient ι 4) n, reward V w' a (read A) l.val := by
  let k := outsideSize ι l.val
  have eq : ∑ i ∈ flags a l.val, earned V D R w' i =
      ordinary V D R k * ∑ i ∈ flags a l.val, w' i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [earned,(in_flags.mp hi).2.2]
  rw [eq]
  have u (d : ℕ) (hd : d ≤ 1) := contribution (a := a) (l := l) ((H k).basic d hd)
    (by unfold payout; norm_num [dyad]; linarith [rate_lower V]) hw hr
  have z := contribution (a := a) (l := l) (H k).both
    (by unfold payout; norm_num [dyad]; linarith [rate_lower V]) hw hr
  have u₀ := u 0 (by decide)
  have u₁ := u 1 le_rfl
  simp only [reward,mix,Finset.expect_add_distrib,← Finset.mul_expect]
  unfold ordinary marksRate
  norm_num [dyad] at u₀ u₁ z
  linarith only [u₀,u₁,z]

lemma singleton_term (hw : ∀ i, 0 ≤ w' i) (hn : Fintype.card ι+6 ≤ n) :
    (1-limit)*(∑ i ∈ byRes binary a, w' i) ≤
      𝔼 A : Draw (Ambient ι 4) n, ∑ i ∈ idleSide a (read A), w' i := by
  unfold idleSide
  simp only [Finset.sum_filter]
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let Q (A : Draw (Ambient ι 4) n) := pick allowed (down x).val (read A) (chart 4 x)
  have e : 𝔼 A, ind (Q A) ≤ ratio ((ones x).card+1) := by
    refine le_trans (mean_le (g := fun A : Draw (Ambient ι 4) n =>
      ind (eligible (down x).val (read A) (chart 4 x))) ?_) ?_
    · intro A
      by_cases h : Q A
      · simp [ind,h,eligible_of_pick h]
      simp [ind,h]; split <;> norm_num
    apply le_of_eq
    apply eligible_prob (j := 4)
    · have := (down x).isLt
      unfold down at *
      dsimp at *
      omega
    · rw [chart_rank]
      simp only [down]
      omega
  have f (A) : (if ¬ Q A then w' x else 0) = (1 - ind (Q A)) * w' x := by
    by_cases h : Q A <;> simp [h,ind]
  change _ ≤ 𝔼 A, if ¬ Q A then w' x else 0
  simp_rw [f,← Finset.expect_mul,Finset.expect_sub_distrib,Fintype.expect_const]
  exact mul_le_mul_of_nonneg_right (sub_le_sub le_rfl
    (e.trans (ratio_high _))) (hw _)

end Shannon.Layer.Active.Chain.Twin
