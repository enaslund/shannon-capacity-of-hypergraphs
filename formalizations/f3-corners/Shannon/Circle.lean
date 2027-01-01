module

public import Shannon.Matching

@[expose] public section

/-!
# From cyclic labels to integers

At the first step the three digits sum to a multiple of the base.
Pass this carry to the third digit at the next position, keeping one
final carry for the whole word. The first two digits are unchanged and
recover the visible letter. The list on the third axis budgets for
any of the three possible incoming carries.
-/

namespace Shannon.TernaryCorner
open Finset
noncomputable section

variable {D A : Type} {b m n : ℕ}

private def pack (q : ℕ) (u : D → ℤ) (x : Fin b → D) (last : ℤ) : ℤ :=
  ∑ i, (q : ℤ)^i.val * u (x i) + (q : ℤ)^b * last

private theorem pack_inj {q : ℕ} (hq : 0 < q) (u : D → ℤ) (hu : Function.Injective u)
    (hd : ∀ i j, u i - u j < (q : ℤ))
    {x y : Fin b → D} {c d : ℤ} (e : pack q u x c = pack q u y d) : x = y ∧ c = d := by
  induction b with
  | zero =>
    exact ⟨Subsingleton.elim _ _,by simpa [pack] using e⟩
  | succ b ih =>
    have key (x : Fin (b+1) → D) (m) :
        pack q u x m = u (x 0) + (q : ℤ) * pack q u (fun i : Fin b => x i.succ) m := by
      unfold pack
      rw [Fin.sum_univ_succ, mul_add, mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      rw [add_assoc]
      congr 1
      rw [show ∑ i : Fin b, (q : ℤ)^i.val * q * u (x i.succ) =
        ∑ i : Fin b, (q : ℤ)*((q : ℤ)^i.val*u (x i.succ)) from
          sum_congr rfl (fun _ _ => by ring)]
      ring
    rw [key,key] at e
    have diff : (q : ℤ) ∣ u (x 0) - u (y 0) := by
      refine ⟨pack q u (fun i : Fin b => y i.succ) d - pack q u (fun i : Fin b => x i.succ) c,?_⟩
      rw [mul_sub]
      linarith
    have small : |u (x 0) - u (y 0)| < (q : ℤ) :=
      abs_lt.mpr ⟨by linarith [hd (y 0) (x 0)], hd _ _⟩
    have hxy := hu (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs diff (by have := abs_lt.mp small; omega)))
    rw [hxy] at e
    obtain ⟨p,t⟩ := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (mul_left_cancel₀ (by positivity : (q : ℤ) ≠ 0) (add_left_cancel e))
    exact ⟨funext (Fin.cases hxy (congrFun p)),t⟩

private theorem carry_sum (q : ℕ) (h : Fin (b+1) → ℤ) :
    ∑ i : Fin b, (q : ℤ)^i.val * (q*h i.succ - h i.castSucc) =
      (q : ℤ)^b * h (Fin.last b) - h 0 := by
  let f (i : Fin (b+1)) := (q : ℤ)^i.val * h i
  have eq (i : Fin b) :
      (q : ℤ)^i.val * (q*h i.succ - h i.castSucc) = f i.succ - f i.castSucc := by
    simp only [f, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  simp_rw [eq]
  rw [sum_sub_distrib]
  have key := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have start : f 0 = h 0 := by simp [f]
  have end' : f (Fin.last b) = (q : ℤ)^b * h (Fin.last b) := by simp [f]
  linarith

/-- Correction of an incoming carry, on the third axis only. -/
def adjust (d : Fin m) (j c : J) : Fin m :=
  ⟨d.val - (if j = 2 then c.val else 0), lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩

structure Circle (g : A → Game) (m : ℕ) (B : ℝ) where
  base : 0 < m
  pos : 0 < B
  digit : A → J → Fin m
  out : A → J
  sum : ∀ a, (digit a 0).val + (digit a 1).val + (digit a 2).val = m * (out a).val
  guard : ∀ a, 2 ≤ (digit a 2).val
  recover : ∀ a d, digit a 0 = digit d 0 → digit a 1 = digit d 1 → a = d
  input : (a : A) → (g a).X → J → Trit
  zero : ∀ a x, input a x 0 + input a x 1 + input a x 2 = 0
  same : ∀ a x y j, input a x j = input a y j → (g a).same x y j
  F : Trit → Fin m → ℝ
  nn : ∀ x i, 0 ≤ F x i
  total : ∀ x, ∑ i, F x i ≤ B
  price : ∀ a x c, (g a).weight x ≤
    rate (∏ j, F (input a x j) (adjust (digit a j) j c))

namespace Circle

variable {g : A → Game} {B : ℝ} (p : Circle g m B)

private def carry (x : Fin b → A) : Fin (b+1) → J :=
  Fin.cases 0 fun i => p.out (x i)

private def part (x : Fin b → A) (j : J) (i : Fin b) :=
  adjust (p.digit (x i) j) j (p.carry x i.castSucc)

private def last (x : Fin b → A) (j : J) : J :=
  if j = 2 then p.carry x (Fin.last b) else 0

private def encode (x : Fin b → A) (j : J) :=
  pack m (fun d : Fin m => d.val) (p.part x j) (-(p.last x j).val)

private theorem inject : Function.Injective (p.encode (b := b)) := by
  intro x y h
  have eq (j : J) (hj : j ≠ 2) (i : Fin b) : p.digit (x i) j = p.digit (y i) j := by
    have z := (pack_inj p.base (fun d : Fin m => d.val)
      (fun _ _ e => Fin.ext (Int.ofNat_inj.mp e))
      (fun a d => by omega) (congrFun h j)).1
    exact Fin.ext (by simpa [part,adjust,hj] using congrArg Fin.val (congrFun z i))
  exact funext fun i => p.recover _ _ (eq 0 (by decide) i) (eq 1 (by decide) i)

private theorem sum_encode (x : Fin b → A) :
    p.encode x 0 + p.encode x 1 + p.encode x 2 = 0 := by
  let h (i : Fin (b+1)) := ((p.carry x i).val : ℤ)
  let v (j) := fun i => ((p.part x j i).val : ℤ)
  have eq (i : Fin b) : v 0 i + v 1 i + v 2 i = (m : ℤ)*h i.succ - h i.castSucc := by
    rw [show h i.succ = ((p.out (x i)).val : ℤ) by simp [h,carry], ← Nat.cast_mul]
    have a := p.guard (x i)
    have c := p.sum (x i)
    have l := (p.carry x i.castSucc).isLt
    simp only [v,part,adjust, show (0 : J) ≠ 2 by decide,show (1 : J) ≠ 2 by decide,
      ite_false,ite_true,Nat.sub_zero,h]
    omega
  have z := carry_sum m h
  have zero : h 0 = 0 := by simp [h,carry]
  rw [zero,sub_zero] at z
  let a (j) := ∑ i : Fin b, (m : ℤ)^i.val * v j i
  have rel : a 0 + a 1 + a 2 = (m : ℤ)^b * h (Fin.last b) := by
    rw [← z]
    unfold a
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_add, ← mul_add, eq]
  simp only [encode,last,pack, show (0 : J) ≠ 2 by decide,show (1 : J) ≠ 2 by decide,
    ite_false,ite_true,Fin.val_zero,Nat.cast_zero,neg_zero,mul_zero,add_zero,mul_neg]
  change a 0 + a 1 + (a 2 + -((m : ℤ)^b * h (Fin.last b))) = 0
  linarith

open scoped Classical in
private def list (v : Fin b → Trit) : Plan ℤ where
  I := (Fin b → Fin m) × J
  label d := pack m (fun i : Fin m => i.val) d.1 (-d.2.val)
  cost d := (∏ i, p.F (v i) (d.1 i)) / (3 * B^b)
  nn d := div_nonneg (prod_nonneg fun _ _ => p.nn _ _) (by have := p.pos; positivity)
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (by have := p.pos; positivity),one_mul,Fintype.sum_prod_type]
    simp only [sum_const,nsmul_eq_mul,card_univ,show Fintype.card J = 3 from Fintype.card_fin _,
      Nat.cast_ofNat, ← mul_sum]
    rw [← Fintype.prod_sum (fun i => p.F (v i))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∏ _ : Fin b, B := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => p.nn _ _)
        (fun i _ => p.total (v i))
      _ = _ := by simp

variable [Fintype A]

include p
private theorem finite [NeZero b] (r : (Fin b → A) → ℝ)
    (h : ∀ w, Earns n (together fun i => g (w i)) (r w)) :
    ∑ w, r w ≤ 9 * (B^2 * capacity corner)^b := by
  classical
  let Y (w : Fin b → A) := ∀ i, (g (w i)).X
  let input (w : Fin b → A) (y : Y w) : (physical b).X :=
    ⟨fun j i => p.input (w i) (y i) j,fun i => p.zero _ _⟩
  let f (w : Fin b → A) (y : Y w) (j : J) i :=
    p.F (p.input (w i) (y i) j) (p.part w j i)
  have pos := p.pos
  have cost (w : Fin b → A) (y : Y w) (j : J) :
      0 ≤ (∏ i, f w y j i) / (3 * B^b) :=
    div_nonneg (prod_nonneg fun _ _ => p.nn _ _) (by positivity)
  have z : Earns (n+1) (physical b) ((∑ w, r w) / (3*B^b)^2) := by
    refine Earns.start h p.encode p.sum_encode p.inject input
      (fun w x y j e i => p.same _ _ _ _ (congrFun e i)) _ cost ?_ (by positivity) ?_
    · intro v j
      refine ⟨p.list (v.val j),fun w y e => ⟨(p.part w j,p.last w j),rfl,?_⟩⟩
      change v.val j = _ at e
      rw [e]
      exact le_rfl
    · intro w y
      change (∏ i, (g (w i)).weight (y i)) ≤ (3*B^b)^2 * (1 *
        rate (∏ j, (∏ i, f w y j i)/(3*B^b)))
      rw [one_mul,prod_div_distrib,prod_const,card_univ,
        show Fintype.card J = 3 from Fintype.card_fin _,prod_comm]
      calc
        _ ≤ ∏ i, rate (∏ j, f w y j i) := prod_le_prod₀
          (fun _ _ => Game.nn _ _) (fun i _ => p.price _ _ _)
        _ = _ := by
          rw [← rate_prod]
          apply (Odd.strictMono_pow (by decide : Odd 3)).injective
          simp only [mul_pow,rate_cube,div_pow]
          field_simp
  have u := (div_le_iff₀ (by positivity : 0 < (3 * B^b)^2)).mp z.bound
  refine u.trans_eq ?_
  rw [mul_pow (B^2),mul_pow (3:ℝ), ← pow_mul B b 2, Nat.mul_comm b 2, pow_mul]
  ring

/-- The only loss for cyclic labels is a factor 9 on the entire word. -/
theorem bound (n : ℕ) : WordBound n g 9 (B^2 * capacity corner) := by
  classical
  intro I _ _ _ r h
  let e := Fintype.equivFin I
  let a := Equiv.arrowCongr e.symm (Equiv.refl A)
  let : NeZero (Fintype.card I) := ⟨Fintype.card_pos.ne'⟩
  rw [← Equiv.sum_comp a r]
  apply p.finite
  intro w
  have l := h (a w)
  change Earns n (together fun i => g (w (e i))) _ at l
  exact Earns.reindex (fun j => g (w j)) e l

end Circle

end
end Shannon.TernaryCorner
