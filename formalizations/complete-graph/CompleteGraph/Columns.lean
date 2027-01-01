module

public import CompleteGraph.Compression
public import CompleteGraph.FourField

@[expose] public section

/-!
# Lists for a short or a long question

The price-one subspace contains each transformed column coordinate.
At price t all indicators on active letters are available. The
expected number of active letters is n times the nonzero frequency.
-/

noncomputable section
namespace Shannon.Complete.Trial
open ListPrice Finset

variable {n : ℕ}

def active (u : Fin n → Color) := univ.filter fun i => u i ≠ 0

def coord (long : Bool) (u : Fin n → Color) (j : Fin (width long)) (i : Fin n) : E :=
  let v := column long (u i)
  match j.val with
  | 0 => v.x
  | 1 => v.y
  | _ => v.z

lemma off (long : Bool) (u : Fin n → Color) (j : Fin (width long)) (x : Fin n)
    (hx : x ∉ active u) : coord long u j x = 0 := by
  simp [active] at hx
  unfold coord
  rw [hx]
  dsimp only
  split <;> cases long <;> rfl

variable {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)

def basis (ht : 0 ≤ t) (ht1 : t ≤ 1) (long : Bool) (u : Fin n → Color) :=
  (compress _ _ (off long u) ht ht1).choose

lemma basis_high (long : Bool) (u : Fin n → Color) (j : Fin (width long)) :
    coord long u j ∈ (basis ht ht1 long u).space 1 :=
  (compress _ _ (off long u) ht ht1).choose_spec.1 j

lemma basis_low (long : Bool) (u : Fin n → Color) (j : Fin n) (hj : u j ≠ 0) :
    point E j ∈ (basis ht ht1 long u).space t :=
  (compress _ _ (off long u) ht ht1).choose_spec.2.1 j (by simp [active,hj])

lemma basis_cost (long : Bool) (u : Fin n → Color) :
    (basis ht ht1 long u).cost ≤ (width long : ℝ)*(1-t) + ((active u).card:ℝ)*t :=
  (compress _ _ (off long u) ht ht1).choose_spec.2.2

lemma high (long : Bool) (u : Fin n → Color) (v : Vec) :
    (fun x => v.dot (column long (u x))) ∈ (basis ht ht1 long u).space 1 := by
  let U := (basis ht ht1 long u).space 1
  have hw : 2 ≤ width long := by cases long <;> decide
  have hx := U.smul_mem v.x (basis_high ht ht1 long u ⟨0,by omega⟩)
  have hy := U.smul_mem v.y (basis_high ht ht1 long u ⟨1,hw⟩)
  have hz : (fun x => v.z*(column long (u x)).z) ∈ U := by
    by_cases h : 2 < width long
    · exact U.smul_mem v.z (basis_high ht ht1 long u ⟨2,h⟩)
    · have he (c : Color) : (column long c).z = 0 := by
        have hl : long = false := by cases long <;> simp_all [width]
        rw [hl]
        revert c
        decide
      simp_rw [he,mul_zero]
      exact U.zero_mem
  exact U.add_mem (U.add_mem hx hy) hz

variable {S : Type} (L : Law S)

lemma one_letter (s : S) (x : Fin n) :
    (∑ u : Fin n → Color, joint (fun _ => L.freq s) u * (if u x ≠ 0 then 1 else 0))
      = 1 - L.freq s 0 := by
  let a (i : Fin n) (c : Color) := L.freq s c * if i = x then
      (if c ≠ 0 then 1 else 0) else 1
  have he (u : Fin n → Color) : joint (fun _ => L.freq s) u * (if u x ≠ 0 then 1 else 0)
      = joint a u := by
    simp only [a,joint,prod_mul_distrib]
    rw [prod_ite_eq' _ _ (fun i => if u i ≠ 0 then (1:ℝ) else 0), ite_eq_left (mem_univ _)]
  simp_rw [he]
  rw [joint_sum,← mul_prod_erase _ _ (mem_univ x)]
  have ho : ∏ j ∈ univ.erase x, ∑ c, a j c = 1 := by
    apply prod_eq_one
    intro j hj
    simp [a,(mem_erase.mp hj).1,L.total]
  rw [ho,mul_one]
  have ha (c : Color) : a x c = L.freq s c - (if c = 0 then L.freq s c else 0) := by
    by_cases h : c = 0 <;> simp [a,h]
  simp_rw [ha]
  simp [sum_sub_distrib,L.total]

lemma mean_active (s : S) (n : ℕ) :
    (∑ u : Fin n → Color, joint (fun _ => L.freq s) u * ((active u).card:ℝ)) =
      n * (1 - L.freq s 0) := by
  have h (u : Fin n → Color) :
      ((active u).card:ℝ) = ∑ i, if u i ≠ 0 then (1:ℝ) else 0 := by
    simp [active,card_filter]
  simp_rw [h,mul_sum]
  rw [sum_comm]
  simp_rw [one_letter]
  simp [mul_sub]

variable [Fintype S] {I : Type} [Fintype I]

def height (long : S → Bool) := ∑ s, L.weight s * (width (long s) : ℝ)
def density := ∑ s, L.weight s * (1 - L.freq s 0)

def build (n : ℕ) (long : S → Bool) (D : Draw I S) {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : D.Marked L p) (ho : D.Ordinary L) :
    Slot E n (prob p : I × (Fin n → Row) → ℝ) (S × (Fin n → Color)) where
  ask := D.ask
  list q := basis ht ht1 (long q.1) q.2
  D a := L.factor (D.shape a.1) (D.mark a.1)
  Dpos _ := L.pos _ _
  ref := Draw.reference L
  ref_nonneg _ := mul_nonneg (L.nonneg _)
    (joint_nonneg _ (fun _ c => L.nn _ c) _)
  projection := D.projection L p hp hm ho

theorem build_cost (n : ℕ) (long : S → Bool) (D : Draw I S) {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : D.Marked L p) (ho : D.Ordinary L) :
    (build ht ht1 L n long D hp hm ho).cost ≤ height L long*(1-t) + density L*n*t := by
  unfold Slot.cost
  rw [Fintype.sum_prod_type]
  unfold height density
  simp only [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  change (∑ u : Fin n → Color, L.weight s * joint (fun _ => L.freq s) u *
      (basis ht ht1 (long s) u).cost) ≤ _
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (basis_cost ht ht1 _ _)
    (mul_nonneg (L.nonneg _) (joint_nonneg _ (fun _ c => L.nn _ c) u))).trans_eq ?_
  simp only [mul_assoc,← mul_sum,mul_add,sum_add_distrib]
  simp_rw [← mul_assoc, ← sum_mul]
  rw [mean_active, joint_const,L.total,one_pow]
  ring

end Shannon.Complete.Trial
