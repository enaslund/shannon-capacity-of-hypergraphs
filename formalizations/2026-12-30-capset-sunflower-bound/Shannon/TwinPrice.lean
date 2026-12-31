module

public import Shannon.TwinAverage

@[expose] public section

/-!
# The expected price of a rank with two insertions
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {D z : ℝ} {P Q : Test E}

def debit (D : ℝ) (j : ℕ) := dyad (j+4)*(reserve D (j+3) + D)

def gain (V : Global cap) (D : ℝ) (j : ℕ) :=
  D - (1-2*dyad (j+4)*(1-2*dyad (j+4)))*debit D j + (1-2*dyad (j+4))*debit (normalRate V) j

def credit (V : Global cap) (D : ℝ) (j d : ℕ) :=
  reserve D d - (1-2*dyad (j+4)*(1-2*dyad (j+4))+
    2*dyad (d+1)*(1-2*dyad (j+4)))*debit D j +
    (1-2*dyad (j+4)+2*dyad (d+1))*debit (normalRate V) j

lemma debit_nonneg (hD : 0 ≤ D) (j : ℕ) : 0 ≤ debit D j :=
  mul_nonneg (dyad_pos _).le (add_nonneg (hD.trans (reserve_ge hD _)) hD)

private lemma small (j : ℕ) : dyad (j+4) ≤ 1/16 :=
  one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- In the earlier rows only a fraction of the flags reach the two
insertions. The spare part of the finite reserve covers the difference. -/
lemma credit_le (V : Global cap) (hD : 0 ≤ D) (j d : ℕ) :
    gain V D j ≤ credit V D j d := by
  have m : reserve D (j+3) ≤ 2*D := by
    unfold reserve
    apply (div_le_iff₀ (divisor _)).mpr
    linarith only [mul_le_mul_of_nonneg_right (small j) hD,hD]
  have e : 2 * debit D j ≤ D := by
    unfold debit
    linarith only [mul_le_mul_of_nonneg_left m (dyad_pos (j+4)).le,
      mul_le_mul_of_nonneg_right (small j) hD,hD]
  have a : 2*(1-2*dyad (j+4))*debit D j ≤ reserve D d := by
    linarith only [e,reserve_ge hD d,mul_nonneg (dyad_pos (j+4)).le (debit_nonneg hD j)]
  have c : (1-dyad (d+1))*reserve D d = D := mul_div_cancel₀ _ (divisor _).ne'
  unfold gain credit
  linarith only [c,mul_le_mul_of_nonneg_left a (dyad_pos (d+1)).le,
    mul_nonneg (dyad_pos (d+1)).le (debit_nonneg (normalRate_nonneg V) j)]

lemma delayed (V : Global cap) (D : ℝ) (j : ℕ) :
    evolve (j+3) (second V D j) ((normalRate V) / den (j+3)) =
      credit V D j (j+3) := by
  have h := ordinary D (j+2)
  have e := ordinary D (j+1)
  have b (x : ℝ) : (1-dyad (j+3)) * reserve x (j+2) = x :=
    mul_div_cancel₀ _ (divisor _).ne'
  have q : dyad (j+3) = 2*dyad (j+4) := by rw [dyad_succ (j+3)]; ring
  change evolve _ _ (reserve (normalRate V) (j+3)) = _
  unfold evolve at h e ⊢
  unfold credit second debit
  rw [q] at h e ⊢
  have r := b D
  have t := b (normalRate V)
  rw [q] at r t
  linarith only [h,congrArg (fun x => (1-2*dyad (j+4))*x) e,
    congrArg (fun x => dyad (j+4)*x) r,congrArg (fun x => dyad (j+4)*x) t]

lemma carry (V : Global cap) (hD : 0 ≤ D) (j d : ℕ) (hd : j+3 ≤ d) :
    credit V D j (d+1) ≤ evolve (d+1) (credit V D j d) (reserve D (d+1)) := by
  have h := ordinary D d
  unfold evolve at h
  have e : dyad (d+1) ≤ dyad (j+4) := by
    unfold dyad
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hD' := debit_nonneg hD j
  have a := mul_nonneg (mul_nonneg (dyad_pos (d+1)).le (sq_nonneg (dyad (j+4)))) hD'
  have a' := mul_nonneg (mul_nonneg (sq_nonneg (dyad (d+1)))
    (show 0 ≤ 1-2*dyad (j+4) by linarith [small j])) hD'
  have b := mul_nonneg (mul_nonneg (dyad_pos (d+1)).le (sub_nonneg.mpr e))
    (debit_nonneg (normalRate_nonneg V) j)
  unfold credit evolve
  rw [dyad_succ (d+1)] at h ⊢
  linarith only [h,a,a',b]

theorem mean (hj : 4 ≤ j) (H : Plan k j V P Q D z) (h : Above (j+2+r) G L s m)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hr : r+4 < n) :
    credit V D j (j+2+r+1) * (∑ i ∈ s, w i) ≤
      𝔼 A : Draw E n, (cost V G w (keep L s (route (late P) (r+2) (read A)) ∪
        keep L m (pick Q r (read A))) - z * (∑ i ∈ keep L m (eligible r (read A)), w i)) := by
  induction r generalizing L s m n with
  | zero =>
    obtain _|_|n := n
    · omega
    · omega
    refine le_trans (mul_le_mul_of_nonneg_right (delayed V D j).symm.le
      (Finset.sum_nonneg fun _ _ => hw _))
      (cut_mean (by omega) (p k rfl).1 h.links p hw (r := 1) (fun A => keep L m (pick Q 0 A))
        (fun A => z * (∑ i ∈ keep L m (eligible 0 A), w i)) (fun _ => subset _ _ _)
        (fun _ => .inl rfl) (fun a => second_mean hj H h p hw a (by omega : 2 < n)))
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [← Nat.add_assoc (j+2) r 1] at h ⊢
    refine le_trans (mul_le_mul_of_nonneg_right (carry V H.pos j (j+2+r+1) (by omega))
        (Finset.sum_nonneg fun _ _ => hw _))
      (cut_mean (by omega) (p k rfl).1 h.links p hw (r := r+2) (fun A => keep L m (pick Q (r+1) A))
        (fun A => z * (∑ i ∈ keep L m (eligible (r+1) A), w i))
        (fun _ => subset _ _ _) (fun _ => .inr ⟨H.value _ (by omega),fun _ hi => (kept.mp hi).2.1⟩) ?_)
    intro a
    have e (B : Rows E) :
        keep L m (pick Q (r+1) (prepend a B)) =
        keep (fun i => cut a (L i)) (keep L m (front a)) (pick Q r B) := by
      ext i
      simp only [kept,and_assoc]
      rfl
    have f (B : Rows E) :
        keep L m (eligible (r+1) (prepend a B)) =
        keep (fun i => cut a (L i)) (keep L m (front a)) (eligible r B) := by
      ext i
      simp only [kept,and_assoc]
      rfl
    simp_rw [e,f]
    exact ih (h.cut a) (p.front h.flags a (subset _ _ _) (fun _ hi => (kept.mp hi).2))
      (by omega)

end Shannon.Layer.Active.Chain.Twin
