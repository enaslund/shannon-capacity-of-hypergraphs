module

public import Shannon.Table

@[expose] public section

/-!
# A polynomial lower bound for a program

Use sixth powers of amplitudes as unnormalized costs. If the nine
normalizing sums on an entry are Zᵢ, its contribution contains the
factor (∏ Zᵢ)^(-2/3). The affine minorant (21 - 2∑ Zᵢ)/3 turns the
payoff into a polynomial. The inequality below also covers zero sums.
-/

namespace Shannon.TernaryCorner.Table
open Finset
noncomputable section

private theorem tangent (Z : J → J → ℝ) (nn : ∀ t j, 0 ≤ Z t j) :
    (∏ t, ∏ j, Z t j)^2 * ((21 - 2 * ∑ t, ∑ j, Z t j)/3)^3 ≤ 1 := by
  let a := (21 - 2 * ∑ t, ∑ j, Z t j)/3
  rcases le_total a 0 with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      ((by decide : Odd 3).pow_nonpos h)) zero_le_one
  have bound (x : ℝ) : x ≤ Real.exp (x-1) := by simpa using Real.add_one_le_exp (x-1)
  have p : (∏ t, ∏ j, Z t j) ≤ Real.exp (∑ t, ∑ j, (Z t j-1)) := by
    simp only [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => nn _ _) fun _ _ =>
      prod_le_prod₀ (fun _ _ => nn _ _) fun _ _ => bound _
  apply le_trans (mul_le_mul (pow_le_pow_left₀
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => nn _ _) p 2)
    (pow_le_pow_left₀ h (bound a) 3) (pow_nonneg h _) (sq_nonneg _))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  simp only [a,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

theorem minorant (A C Z : J → J → ℝ) (nn : ∀ t j, 0 ≤ Z t j)
    (h : ∀ t j, A t j ^ 6 = C t j * Z t j) :
    (∏ t, ∏ j, (A t j)^4) * ((21 - 2 * ∑ t, ∑ j, Z t j)/3) ≤
      rate (∏ t, ∏ j, C t j) := by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (rate_nonneg _)
  have e : (∏ t, ∏ j, A t j ^ 4)^3 = (∏ t, ∏ j, C t j)^2 * (∏ t, ∏ j, Z t j)^2 := by
    simp only [← prod_pow, ← prod_mul_distrib,← mul_pow, ← h, ← pow_mul]
  rw [mul_pow,e, mul_assoc,rate_cube]
  exact mul_le_of_le_one_right (sq_nonneg _) (tangent Z nn)

/-- Sum over a menu of unnormalized probabilities. -/
def mass (U : ℕ → ℝ) (m : ℕ) := ∑ a : Fin (count m), U (start m + a.val)^6

theorem mass_nn (U m) : 0 ≤ mass U m :=
  sum_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 6) _

def offer (U : ℕ → ℝ) (m : ℕ) : Plan ℤ where
  I := Fin (count m)
  label i := (slot m i.val : ℤ) - 7
  cost i := U (start m + i.val)^6 / mass U m
  nn _ := div_nonneg (Even.pow_nonneg (by decide : Even 6) _) (mass_nn _ _)
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self_le_one _

variable {d : Table} {b : ℕ}

def normal (d : Table) (U : ℕ → ℝ) (u : ℕ) := mass U (d.rangeOf u)
def pay (d : Table) (U : ℕ → ℝ) (u : ℕ) := U u ^ 6 / d.normal U u

theorem fits.offer_and_pay (U : ℕ → ℝ) {e : Entry} {t j : ℕ} (h : d.fits e t j) :
    (offer U (d.menu (key e t j))).offers ((label e t j : ℤ) - 7) (d.pay U (pick e t j)) ∧
    U (pick e t j)^6 = d.pay U (pick e t j) * d.normal U (pick e t j) := by
  let m := d.menu (key e t j)
  let u := pick e t j
  obtain ⟨eq,lo,hi,lab⟩ := h
  let i : Fin (count m) := ⟨u-start m, by unfold u m; omega⟩
  have id : start m + i.val = u := Nat.add_sub_of_le lo
  have z : d.normal U u = mass U m := by
    change mass U (d.rangeOf (pick e t j)) = _
    rw [eq]
    change mass U (Nat.land m 16383) = _
    unfold mass
    rw [(bounds m).1,(bounds m).2]
  constructor
  · refine ⟨i,congrArg (fun v : ℕ => (v : ℤ) - 7) lab,?_⟩
    change U u ^ 6 / d.normal U u ≤ U (start m + i.val)^6 / mass U m
    rw [id,z]
  · change U u ^ 6 = U u ^ 6 / d.normal U u * d.normal U u
    rw [z]
    by_cases a : mass U m = 0
    · have lb : U u ^ 6 ≤ mass U m := by
        rw [← id]
        exact single_le_sum (f := fun a : Fin (count m) => U (start m + a.val)^6)
          (fun _ _ => Even.pow_nonneg (by decide : Even 6) _) (mem_univ i)
      rw [a] at lb ⊢
      rw [mul_zero]
      exact le_antisymm lb (Even.pow_nonneg (by decide : Even 6) _)
    · exact (div_mul_cancel₀ _ a).symm

def Valid.program (h : d.Valid b) (F : Fin b → Law) (U : ℕ → ℝ) :
    Program 3 (together fun k => liftGame (F k)) where
  E := Fin d.rows
  input i k := ⟨fun j => trit (input (d.entry i.val) j.val) k.val, h.trit_sum i k⟩
  lab t i := signed (d.entry i.val) t
  zero t i := h.zero i t
  determine := h.determine
  cost t i j := d.pay U (pick (d.entry i.val) t.val j.val)
  nn _ _ _ := div_nonneg (Even.pow_nonneg (by decide : Even 6) _) (mass_nn _ _)
  cover := fun t i j => by
    refine ⟨offer U (d.menu (key (d.entry i.val) t.val j.val)),fun l e r => ?_⟩
    rw [key_eq t j (trit_inj ((h i).2.1 j) ((h l).2.1 j) e) r]
    exact (fits.offer_and_pay U ((h l).2.2.2.2 t j)).1

def base (F : Fin b → Law) (j : J) (r : ℕ) := (∏ k, F k j (trit r k.val))^4

def factor {α : Type} [CommMonoid α] (B : J → ℕ → α) (C : ℕ → α) (e : Entry) :=
  (∏ j, B j (input e j.val)) * ∏ t : J, ∏ j : J, C (pick e t.val j.val)

def charge {α : Type} [AddCommMonoid α] (Z : ℕ → α) (e : Entry) := ∑ t : J, ∑ j : J, Z (pick e t.val j.val)

def score (d : Table) (B : J → ℕ → ℝ) (C Z : ℕ → ℝ) :=
  (21 * ∑ i : Fin d.rows, factor B C (d.entry i.val) -
    2 * ∑ i : Fin d.rows, factor B C (d.entry i.val) * charge Z (d.entry i.val)) / 3

def value (d : Table) (F : Fin b → Law) (U : ℕ → ℝ) :=
  d.score (base F) (fun i => U i ^ 4) (d.normal U)

theorem Valid.earns (h : d.Valid b) (F : Fin b → Law) (U : ℕ → ℝ) :
    Earns 3 (together fun k => liftGame (F k)) (d.value F U) := by
  refine ⟨h.program F U, ?_⟩
  rw [value,score,mul_sum,mul_sum,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro i _
  let e := d.entry i.val
  let a (t j : J) := pick e t.val j.val
  have l := minorant (fun t j => U (a t j)) (fun t j => d.pay U (a t j))
    (fun t j => d.normal U (a t j)) (fun _ _ => mass_nn _ _)
    (fun t j => (fits.offer_and_pay U ((h i).2.2.2.2 t j)).2)
  let W := ∏ j, base F j (input e j.val)
  have lp : 0 ≤ W := prod_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 4) _
  have w : (together fun k => liftGame (F k)).weight ((h.program F U).input i) = W := by
    change (∏ k, (∏ j, F k j (trit (input e j.val) k.val))^4) = _
    simp only [W,base,prod_pow]
    rw [prod_comm]
  change _ ≤ (together fun k => liftGame (F k)).weight ((h.program F U).input i) *
    rate (∏ t, ∏ j, d.pay U (a t j))
  rw [w]
  apply le_trans _ (mul_le_mul_of_nonneg_left l lp)
  dsimp only [factor,charge,a,W,e]
  exact le_of_eq (by ring)

theorem Valid.solo (h : d.Valid 1) (F : Law) (U : ℕ → ℝ) :
    Earns 3 (liftGame F) (d.value (fun _ : Fin 1 => F) U) := by
  apply (h.earns (fun _ => F) U).map (fun x => x 0)
  · intro x y j e k
    rw [Subsingleton.elim k 0]
    exact e
  · intro x
    exact le_of_eq (Fin.prod_univ_one (fun i => (liftGame F).weight (x i)))

end
end Shannon.TernaryCorner.Table
