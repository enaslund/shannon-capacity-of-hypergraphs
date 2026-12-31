module

public import Shannon.ChainPlan
public import Shannon.ChainAxes

@[expose] public section

/-!
# Averaging the rank groups

The same constants work for arbitrary nonnegative word weights.
A finite product bounds the probability of promotion from above,
and the sum of the failure probabilities bounds it from below.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}

attribute [local instance high] choiceEq
variable {a : Fin 3} {A : Rows (Ambient ι j)}


def lower (j : ℕ) := dyad (j+2) * (1-2*dyad j)
def upper (j : ℕ) := share j 1

lemma min_share (j r : ℕ) : lower j ≤ share j r :=
  mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right (dyad_pos _).le) (product_lower j _)) (dyad_pos _).le

lemma max_share (j r : ℕ) : share j (r+1) ≤ upper j := by
  have h (i : ℕ) : product j (i+1) ≤ product j i :=
    mul_le_of_le_one_left (product_nonneg _ _) (sub_le_self _ (dyad_pos _).le)
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    exact (mul_le_mul_of_nonneg_left (h (r+1+2)) (dyad_pos _).le).trans ih

lemma flags_mass (w : Word ι → ℝ) (a : Fin 3) :
    ∑ l : Slot ι, ∑ i ∈ flags a l.val, w i = ∑ i ∈ byRes single a, w i := by
  have e (l : Slot ι) : flags a l.val = (byRes single a).filter (fun x => up x = l) := by
    ext x
    simp [flags,up,Fin.ext_iff]
  simp_rw [e]
  exact Finset.sum_fiberwise _ _ _

lemma marks_mass (w : Word ι → ℝ) (a : Fin 3) :
    ∑ l : Slot ι, ∑ i ∈ marks a l.val, w i = ∑ i ∈ byRes binary a, w i := by
  have e (l : Slot ι) : marks a l.val = (byRes binary a).filter (fun x => down x = l) := by
    ext x
    simp [marks,down,Fin.ext_iff]
  simp_rw [e]
  exact Finset.sum_fiberwise _ _ _

variable {D : ℕ → ℝ} {w' : Word ι → ℝ} {l : Slot ι}

def gain (V : Global cap) (D : ℕ → ℝ) (j k : ℕ) := D k - loss V (D k) j

def earned (V : Global cap) (D : ℕ → ℝ) (j : ℕ) (w : Word ι → ℝ) (x : Word ι) :=
  gain V D j (outsideSize ι (ones x).card) * w x

lemma flag_term (H : ∀ k, Input (Ambient ι j) V k j (D k)) (hw : ∀ i, 0 ≤ w' i) (hr : l.val+3 < n) :
    ∑ i ∈ flags a l.val, earned V D j w' i +
        rate V * lower j * (∑ i ∈ marks a l.val, w' i) ≤
      𝔼 A : Draw (Ambient ι j) n, cost V (words ι) w' (cohort a (read A) l) := by
  let k := outsideSize ι l.val
  have eq : ∑ i ∈ flags a l.val, earned V D j w' i = gain V D j k * ∑ i ∈ flags a l.val, w' i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [earned,(in_flags.mp hi).2.2]
  rw [eq]
  have h := above ι j l.val a
  have f := above_mean ⟨fun e => rot e,fun e => swap e⟩ (H k) h (scope ι j l.val a) hw hr
  have m := mass_mean w' (chart j) (marks a l.val)
    (fun A : Draw (Ambient ι j) n => promote l.val (read A)) (p := share j l.val)
    (fun _ hi => promote_prob hr (h.dim hi))
  simp only [net,Finset.expect_sub_distrib,← Finset.mul_expect,m] at f
  rw [le_sub_iff_add_le] at f
  refine le_trans ?_ f
  rw [← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (credit_le V (H k).pos _ _) (Finset.sum_nonneg fun i _ => hw i))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_share _ _)
      (le_trans (by norm_num : (0:ℝ) ≤ 1/4) (rate_lower V))) (Finset.sum_nonneg fun i _ => hw i))

lemma singleton_term (j : ℕ) (hw : ∀ i, 0 ≤ w' i) (hn : Fintype.card ι+5 ≤ n) :
    (1-upper j)*(∑ i ∈ byRes binary a, w' i) ≤
      𝔼 A : Draw (Ambient ι j) n, ∑ i ∈ ordinarySide a (read A), w' i := by
  unfold ordinarySide
  simp only [Finset.sum_filter]
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let Q (A : Draw (Ambient ι j) n) := promote (down x).val (read A) (chart j x)
  have e : 𝔼 A, ind (Q A) = share j ((ones x).card+1) := by
    apply promote_prob
    · have := (down x).isLt
      omega
    · rw [chart_rank]
      simp only [down]
      omega
  have f (A) : (if ¬ Q A then w' x else 0) = (1 - ind (Q A)) * w' x := by
    by_cases h : Q A <;> simp [h,ind]
  change _ ≤ 𝔼 A, if ¬ Q A then w' x else 0
  simp_rw [f,← Finset.expect_mul,Finset.expect_sub_distrib,Fintype.expect_const,e]
  exact mul_le_mul_of_nonneg_right (sub_le_sub le_rfl (max_share _ _)) (hw _)

def amounts (V : Global cap) (D : ℕ → ℝ) (j : ℕ) (w : Word ι → ℝ) (a : Fin 3) : Fin 2 → ℝ :=
  ![∑ i ∈ byRes single a, earned V D j w i +
      rate V * lower j * (∑ i ∈ byRes binary a, w i),
    (1-upper j)*(∑ i ∈ byRes binary a, w i)]

lemma residue_amount (H : ∀ k, Input (Ambient ι j) V k j (D k)) (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) :
    ordered.price V (amounts V D j w' a) ≤
      cost V (words ι) w' (Finset.univ.filter fun x => res x = a) := by
  let n := Fintype.card ι+5
  let f (A : Draw (Ambient ι j) n) := pool V w' a (read A)
  have p : ∀ i, amounts V D j w' a i ≤ 𝔼 A, f A i := by
    intro i
    fin_cases i
    · change ∑ i ∈ byRes single a, earned V D j w' i +
        rate V * lower j * (∑ i ∈ byRes binary a, w' i) ≤
        𝔼 A : Draw (Ambient ι j) n, ∑ l, cost V (words ι) w' (cohort a (read A) l)
      rw [← flags_mass,← marks_mass,Finset.mul_sum,
        ← Finset.sum_add_distrib,Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun l _ => flag_term H hw (by unfold n; omega)
    · exact singleton_term j hw le_rfl
  have hf (A i) : 0 ≤ f A i := pool_nonneg _ _ hw _ _ _
  refine (ordered.mono V (fun i => mean_nonneg _ fun A => hf A i) p).trans ?_
  exact (price_mean V ordered f hf).trans
    ((mean_le fun A => pool_price _ _ hw a (read A)).trans (Fintype.expect_const _).le)

end Shannon.Layer.Active.Chain
