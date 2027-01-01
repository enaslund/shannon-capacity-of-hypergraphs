module

public import F5AP.Columns
public import F5AP.Punctured

/-!
# The numerical certificates

For both periods the second component of the starting column is k.
In the main period, apply the length-twelve layer first and use its
output at the reference prices as input to the length-eleven layer.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined.Num

def midX := last.top mainX k g p u
def midY := last.bot mainX k g p u

lemma min_line : 3*k ≤ p := by decide +kernel
lemma aux_test : aux.Test auxX k p u g := by decide +kernel
lemma last_test : last.Test mainX k p u g := by decide +kernel
lemma first_test : first.Test midX midY p u g := by decide +kernel

lemma aux_gain :
    (d^20*e+1)*auxX ≤ aux.top auxX k g p u ∧ (d^20*e+1)*k ≤ aux.bot auxX k g p u := by
  decide +kernel

lemma aux_loss :
    loss (aux.top auxX k g) p u ≤ d^20*11*auxX ∧
    loss (aux.bot auxX k g) p u ≤ d^20*11*k := by
  decide +kernel

lemma main_gain :
    (d^41+1)*mainX ≤ first.top midX midY g p u ∧
    (d^41+1)*k ≤ first.bot midX midY g p u := by
  decide +kernel

lemma aux_cost (a b c : ℕ) : (aux.mat a b c).cost = d^20*budget a := by
  have h (t i j r : ℕ) : (eight t i j r).cost = j^7*r := by
    change r*j*j*j*j*j*j*j = _
    ring
  change d*d*d*(d*(d*(d*width d 5)))*(eight k a d (budget a)).cost = _
  rw [h, ← mul_assoc,show d*d*d*(d*(d*(d*width d 5)))*d^7 = d^20 by decide +kernel]

lemma main_cost (b c : ℕ) : ((first.mat p b c).mul (last.mat p b c)).cost = d^41 := by
  change (d*d*d*(d*(d*(d*width d 4)))*(upper p).cost)*
    (d*d*d*(d*(d*(d*width d 5)))*(upper p).cost) = _
  decide +kernel

end Shannon.Five.Refined.Num

/-!
## Growth contradictions

A smaller line price reduces the cost of the auxiliary period.
That saving more than covers the loss in either output, so the
auxiliary period forces the reference line price.
-/

namespace Shannon.Five.Refined.Num
open Tensor

lemma saved_cost (a : ℕ) : e = budget a+11*(p-a) := by
  have h := (Nat.mul_le_mul_left 11 (Nat.sub_le p a)).trans (show 11*p ≤ e by decide +kernel)
  exact (Nat.sub_add_cancel h).symm

lemma pay_loss {c v m n x r s l : ℕ} (eq : v = m+11*n) (gain : (c*v+1)*x ≤ r)
    (bound : r ≤ s+l*n) (hl : l ≤ c*11*x) : (c*m+1)*x ≤ s := by
  apply Nat.le_of_add_le_add_right (b := c*11*x*n)
  rw [show (c*m+1)*x+c*11*x*n = (c*v+1)*x by rw [eq]; ring]
  exact gain.trans (bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right n hl) s))

variable {T : Graph} {v : Global T} {a b h : ℕ}

lemma auxiliary (ha : 3*k ≤ a) (hp : a ≤ p) (hu : b ≤ u) (hb : u-b ≤ p-a+2*h)
    (mv : Mat.Valid v (aux.mat a b (g+h))) : False := by
  have r := aux_good.compare aux_test ha hp hu hb
  have s : (aux.mat a b (g+h)).Sends auxX k ((d^20*budget a+1)*auxX) ((d^20*budget a+1)*k) :=
    ⟨pay_loss (saved_cost a) aux_gain.1 r.1 aux_loss.1,
      pay_loss (saved_cost a) aux_gain.2 r.2 aux_loss.2⟩
  rw [← aux_cost a b (g+h)] at s
  apply s.impossible mv _ (by decide +kernel)
  rw [aux_cost]
  have hx : 11*p < e := by decide +kernel
  exact Nat.mul_pos (by decide +kernel) (Nat.sub_pos_of_lt
    (lt_of_le_of_lt (Nat.mul_le_mul_left 11 (Nat.sub_le p a)) hx))

lemma main (hu : b ≤ u) (hb : u-b ≤ 2*h)
    (mv : Mat.Valid v ((first.mat p b (g+h)).mul (last.mat p b (g+h)))) : False := by
  have f := first_good.send first_test min_line hu hb
  have l := last_good.send last_test min_line hu hb
  have r := (f.mul l).weaken main_gain.1 main_gain.2
  rw [← main_cost b (g+h)] at r
  exact r.impossible mv (by rw [main_cost]; decide +kernel) (by decide +kernel)

end Shannon.Five.Refined.Num

/-!
## Rounding the weights

Measure the line and the eight-point set from below in integer units.
A larger eight-point price makes the lower bound on the eleven-point
price smaller. The inequality below allows us to pay a uniform price
for each of the three return alphabets.
-/

namespace Shannon.Five.Refined.Num
open Tensor

def unit : ℝ := (k : ℝ)⁻¹

lemma k_pos : 0 < (k : ℝ) := by norm_num [k]
lemma pos : 0 < unit := inv_pos.mpr k_pos
lemma one : k*unit = 1 := mul_inv_cancel₀ k_pos.ne'
lemma seven_le : w*unit ≤ Seven.bound := by norm_num [w,unit,k,Seven.bound]
lemma eight_le : g*unit ≤ Eight.bound := by norm_num [g,unit,k,Eight.bound]

lemma measure {x : ℝ} {n : ℕ} (h : n*unit ≤ x) :
    ∃ i : ℕ, (n+i : ℕ)*unit ≤ x ∧ x ≤ (n+i+1 : ℕ)*unit := by
  have hq := (le_div_iff₀ pos).mpr h
  have hs := Nat.le_floor hq
  refine ⟨⌊x/unit⌋₊-n,?_⟩
  rw [Nat.add_sub_of_le hs,Nat.cast_add,Nat.cast_one]
  exact ⟨(le_div_iff₀ pos).mp (Nat.floor_le ((Nat.cast_nonneg _).trans hq)),
    (div_le_iff₀ pos).mp (Nat.lt_floor_add_one _).le⟩

def adjusted (a h : ℕ) := u-(p-a+2*h)

lemma adjustment (a h : ℕ) : adjusted a h ≤ u ∧ u-adjusted a h ≤ p-a+2*h := by
  unfold adjusted
  omega

private lemma product_bound {a p u k g w : ℕ} (h : ℕ) (ha : a ≤ p)
    (hk : k ≤ g+1-2*k) (hu : u ≤ 2*(g+1-2*k))
    (hd : u*(g+1-2*k) ≤ k*(38*k+p+w)) :
    (u-(p-a+2*h))*(g+h+1) ≤ k*(38*k+a+w+2*(u-(p-a+2*h))) := by
  by_cases he : p-a+2*h ≤ u
  · let b := u-(p-a+2*h)
    let d := g+1-2*k
    have lo : 2*k ≤ g+1 := by omega
    have de : d+2*k = g+1 := Nat.sub_add_cancel lo
    have m : b+(p-a+2*h) = u := Nat.sub_add_cancel he
    have f : b*h ≤ 2*d*h := Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hu)
    have i : k*(p-a) ≤ d*(p-a) := Nat.mul_le_mul_right _ hk
    rw [← m] at hd
    change (b+(p-a+2*h))*d ≤ _ at hd
    change b*(g+h+1) ≤ k*(38*k+a+w+2*b)
    rw [show g+h+1 = d+h+2*k by omega]
    have ih := congrArg (k*·) (Nat.sub_add_cancel ha)
    linarith only [hd,f,i,ih]
  · rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
    exact Nat.zero_le _

lemma adjusted_price {a : ℕ} (ha : a ≤ p) (h : ℕ) :
    adjusted a h*(g+h+1) ≤ k*(38*k+a+w+2*adjusted a h) :=
  product_bound h ha (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Shannon.Five.Refined.Num

/-!
## Actual prices under the proposed upper bound

The same valuation is used in both periods. On a line, domination
of the punctured capacity gives the starting price three. The
restricted position charges only for its nonzero first digit and
two unrestricted digits.
-/

namespace Shannon.Five.Refined.Num
open Tensor

lemma product_units {m n j : ℕ} (h : m*n ≤ k*j) : m*unit*(n*unit) ≤ j*unit := by
  rw [mul_mul_mul_comm,← Nat.cast_mul]
  have g := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) (mul_pos pos pos).le
  rwa [Nat.cast_mul k j,mul_mul_mul_comm (k : ℝ) (j : ℝ),one,one_mul] at g

variable {T : Graph} {v : Global T} {a h : ℕ}

lemma line_start (v : Global T) : (3*k : ℕ)*unit ≤ val v (digits nz) := by
  have ht : ({i : F | i ≠ 0} : Set F).Nonempty := ⟨1,by decide⟩
  rw [Nat.cast_mul,mul_assoc,one,mul_one,nz_set]
  have h' : capacity P5nz ≤ val v {i : F | i ≠ 0} := by
    rw [val,dite_eq_left ht]
    exact v.dominate (graph _ ht) (fun _ => rfl)
  exact le_trans (by norm_num) (Punctured.record.le.trans h')

lemma line_upper (v : Global T) (ha : a*unit ≤ val v (digits nz)) (le : a ≤ p)
    (hh : val v (pts Eight.letters) ≤ (g+h+1 : ℕ)*unit)
    {D : List ℕ} (r : Eight.Return v D) :
    adjusted a h*unit ≤ val v (pts D) := by
  have e : 0 < val v (pts Eight.letters)-2 :=
    sub_pos.mpr (lt_of_lt_of_le (by norm_num [Eight.bound]) (Eight.lower v))
  apply le_of_mul_le_mul_right _ e
  have f := (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (Nat.cast_nonneg (adjusted a h)) pos.le)).trans
    (product_units (adjusted_price le h))
  push_cast at f
  unfold Eight.Return at r
  linarith only [f,r,ha,seven_le,one]

lemma returns (K : Lines v d k a) (hu : K.unit = unit) (le : a ≤ p)
    (hh : val v (pts Eight.letters) ≤ (g+h+1 : ℕ)*unit) :
    Eleven K (adjusted a h) := by
  have ha := K.line
  rw [hu] at ha
  have price {D} (r : Eight.Return v D) : K.room.Pays (pts D) (adjusted a h) :=
    ⟨K.toScale.sub _,by change _ * K.unit ≤ _; rw [hu]; exact line_upper v ha le hh r⟩
  exact ⟨price (Eight.before_bound v),price (Eight.back_bound v),price (Eight.last_bound v)⟩

def setting (ht : val v (digits full) ≤ target) (ha : a*unit ≤ val v (digits nz)) :
    Lines v d k a :=
  ⟨⟨unit,pos,one.le,(pow_le_pow_left₀ (val_nonneg _ _) ht 3).trans
    (by norm_num [target,d,k,unit])⟩,ha⟩

lemma restricted_bound (ht : val v (digits full) ≤ target) (le : a ≤ p)
    (ha : val v (digits nz) ≤ (a+1 : ℕ)*unit) :
    val v restricted ≤ budget a*unit := by
  have hu : 0 ≤ (a+1 : ℕ)*unit := mul_nonneg (Nat.cast_nonneg _) pos.le
  rw [restricted,val_prod,val_prod,← sq]
  refine (mul_le_mul ha (pow_le_pow_left₀ (val_nonneg _ _) ht 2) (sq_nonneg _) hu).trans ?_
  have hb : (p+1 : ℕ)*target^2 ≤ e := by norm_num [p,target,e]
  have hq : (11 : ℝ) ≤ target^2 := by norm_num [target]
  have n := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le)
    (sub_nonneg.mpr hq)
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ pos.le
  have he := congrArg (Nat.cast : ℕ → ℝ) (saved_cost a)
  push_cast [Nat.cast_sub le] at he hb ⊢
  linarith only [he,hb,n]

end Shannon.Five.Refined.Num

/-!
## The 123-coordinate period

Take a valuation exact on the full alphabet. Under the proposed
upper bound the auxiliary period forces the punctured-line price.
At that price, the two unrestricted layers yield the contradiction.
-/

namespace Shannon.Five.Refined.Num
open Tensor

variable {T : Graph} {v : Global T}

lemma forced (ht : val v (digits full) ≤ target) :
    p*unit < val v (digits nz) := by
  obtain ⟨i,ha,hb⟩ := measure (line_start v)
  obtain ⟨h,hg,hh⟩ := measure (eight_le.trans (Eight.lower v))
  by_contra! bad
  have le : 3*k+i ≤ p := Nat.cast_le.mp (le_of_mul_le_mul_right (ha.trans bad) pos)
  let K := setting ht ha
  have high := Nat.le_add_right (3*k) i
  have f := aux_valid K high (returns K rfl le hh) hg (restricted_bound ht le hb)
  exact auxiliary high le (adjustment _ h).1 (adjustment _ h).2 f

theorem record : 3.341473276251713614155991730449 < capacity P5 := by
  obtain ⟨T,v,he⟩ := exact_full
  rw [← he]
  by_contra! ht
  obtain ⟨h,hg,hh⟩ := measure (eight_le.trans (Eight.lower v))
  let K := setting ht (forced ht).le
  have f := period_valid K min_line (returns K rfl le_rfl hh) hg seven_le
  have a := (adjustment p h).2
  rw [Nat.sub_self,zero_add] at a
  exact main (adjustment p h).1 a f

end Shannon.Five.Refined.Num
