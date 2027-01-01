module

public import CompleteGraph.Greedy

@[expose] public section

/-!
# Exact expected cost of a priced basis

The contribution of an ordinary letter is its price times the active
probability. The correction below unit price is the mean rank increase
times the shortfall from one.
-/

noncomputable section
namespace Shannon.Complete.Trial.Rank
open ListPrice Finset

variable {S I : Type} [Fintype S] [Fintype I] {n : ℕ}
  (L : Law S) (long : S → Bool)

def increment (i : Fin n) :=
  ∑ s, L.weight s * ∑ u : Fin n → Color, joint (fun _ => L.freq s) u * flag (long s) u i

lemma inc_nn (i : Fin n) : 0 ≤ increment L long i :=
  sum_nonneg fun _ _ => mul_nonneg (L.nonneg _) (sum_nonneg fun _ _ =>
    mul_nonneg (joint_nonneg _ (fun _ c => L.nn _ c) _) (flag_nonneg _ _ _))

lemma inc_bound (n : ℕ) : ∑ i : Fin n, increment L long i ≤ height L long := by
  unfold increment height
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (L.nonneg s)
  simp_rw [← mul_sum]
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (count _ _)
    (joint_nonneg _ (fun _ c => L.nn s c) u)).trans_eq ?_
  rw [← sum_mul,joint_const,L.total,one_pow,one_mul]

def average (p : Prices n) :=
  density L * (∑ i, p.value i) + ∑ i, increment L long i * max (1-p.value i) 0

lemma average_pos (p : Prices n) (hd : 0 < density L) (hp : 0 < ∑ i, p.value i) :
    0 < average L long p :=
  add_pos_of_pos_of_nonneg (mul_pos hd hp) (sum_nonneg fun _ _ =>
    mul_nonneg (inc_nn _ _ _) (le_max_right _ _))

variable (v : Prices n) (D : Draw I S) {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : D.Marked L p) (ho : D.Ordinary L)

def slot : Slot E n (prob p : I × (Fin n → Row) → ℝ) (S × (Fin n → Color)) where
  ask := D.ask
  list q := list v (long q.1) q.2
  D a := L.factor (D.shape a.1) (D.mark a.1)
  Dpos _ := L.pos _ _
  ref := Draw.reference L
  ref_nonneg _ := mul_nonneg (L.nonneg _)
    (joint_nonneg _ (fun _ c => L.nn _ c) _)
  projection := D.projection L p hp hm ho

private def fee (v : Prices n) (b : Bool) (u : Fin n → Color) (i : Fin n) :=
  (list v b u).price i

omit [Fintype S] in
private lemma price_sum (s : S) (i : Fin n) :
    (∑ u : Fin n → Color, joint (fun _ => L.freq s) u *
        fee v (long s) u i) =
      (1-L.freq s 0)*v.value i +
      (∑ u : Fin n → Color, joint (fun _ => L.freq s) u * flag (long s) u i) *
        max (1-v.value i) 0 := by
  simp only [fee,list,mul_add,← mul_assoc,sum_add_distrib,← sum_mul,one_letter]

theorem slot_cost : (slot L long v D hp hm ho).cost = average L long v := by
  unfold Slot.cost
  rw [Fintype.sum_prod_type]
  have for_shape (s : S) :
      (∑ u : Fin n → Color, L.weight s * joint (fun _ => L.freq s) u *
        (list v (long s) u).cost) =
      ∑ i, (L.weight s * (1-L.freq s 0)*v.value i +
        (L.weight s * ∑ u : Fin n → Color, joint (fun _ => L.freq s) u * flag (long s) u i) *
          max (1-v.value i) 0) := by
    have e (u : Fin n → Color) : (list v (long s) u).cost =
        ∑ i : Fin n, fee v (long s) u i := rfl
    simp only [e,mul_assoc,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,price_sum, mul_add]
    simp only [mul_sum,← mul_assoc]
  change (∑ s, ∑ u : Fin n → Color, L.weight s * joint (fun _ => L.freq s) u *
    (list v (long s) u).cost) = _
  simp_rw [for_shape]
  rw [sum_comm]
  simp only [average,density,increment,mul_sum,sum_add_distrib,sum_mul]

end Shannon.Complete.Trial.Rank
