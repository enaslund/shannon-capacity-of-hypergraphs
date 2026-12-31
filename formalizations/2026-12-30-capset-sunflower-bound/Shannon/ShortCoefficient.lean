module

public import Shannon.ShortSeries

@[expose] public section

/-!
# Integer coefficients of the finite gain

Clear a common denominator at each depth before subtracting. The
signs of the resulting numerators follow from the binomial averages.
-/

noncomputable section
namespace Shannon.Layer.Active.Short
set_option backward.isDefEq.respectTransparency false

def startNum (k n : ℕ) :=
  8*(2*k-1)^n + 7*(2*k-2)^n + 2*n*(2*k-2)^(n-1)

def stepNum (k n : ℕ) :=
  8*(4*k-1)^n + (4*k-4)^n + 2*n*(4*k-2)^(n-1) -
    (9*(4*k-2)^n + 8*n*(4*k-4)^(n-1))

def startDen (k n : ℕ) := 25*(2*k)^n
def stepDen (k n : ℕ) := 50*(4*k)^n

private lemma zero_count (k n : ℕ) (i j : ℕ) (hk : 0 < k) (ij : i ≤ j) (hj : 0 < j) :
    none (i/(j*(k:ℝ))) n = ((j*k-i:ℕ) : ℝ)^n / ((j*k:ℕ):ℝ)^n := by
  have h := Nat.le_mul_of_pos_right j hk
  rw [none,Nat.cast_sub (ij.trans h),Nat.cast_mul,← div_pow]
  congr 1
  field_simp

private lemma one_count (k n : ℕ) (j : ℕ) (hk : 0 < k) (hj : 0 < j) :
    once (1/k) n = ((j*n:ℕ):ℝ) * ((j*k-j:ℕ) : ℝ)^(n-1) / ((j*k:ℕ):ℝ)^n := by
  cases n with
  | zero => simp [once]
  | succ n =>
    have e := zero_count k n j j hk le_rfl hj
    rw [show (j:ℝ)/(j*k)=1/k by field_simp] at e
    rw [once,Nat.succ_sub_one,← none,e,pow_succ _ n]
    push_cast
    field_simp

private lemma sub_cast {m n D : ℕ} {x : ℝ} (hd : 0 < D) (hx : 0 ≤ x)
    (e : x = ((m:ℝ)-n)/D) : ((m-n:ℕ) : ℝ)/D = x := by
  have h : 0 ≤ (m:ℝ)-n := by
    rw [← (eq_div_iff (by positivity : (D:ℝ) ≠ 0)).mp e]
    positivity
  have l : n ≤ m := by exact_mod_cast (sub_nonneg.mp h)
  rw [Nat.cast_sub l,e]

private lemma start_formula (k n : ℕ) (hk : 0 < k) :
    base (1/k) n = (startNum k n : ℝ)/startDen k n := by
  have a := zero_count k n 1 2 hk (by decide) (by decide)
  have b := zero_count k n 2 2 hk (by decide) (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at a b
  rw [show (2:ℝ)/(2*k)=1/k by field_simp] at b
  unfold base
  rw [show (1:ℝ)/k/2=1/(2*k) by ring,a,b,one_count k n 2 hk (by decide)]
  unfold startNum startDen
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem start_eq (d n : ℕ) :
    (startNum (2^d) n : ℝ)/startDen (2^d) n = base (1/2^d) n := by
  have e := start_formula (2^d) n (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
  exact e.symm

private lemma step_formula (k n : ℕ) (hk : 0 < k) :
    increment (1/k) n =
      (((8*(4*k-1)^n + (4*k-4)^n + 2*n*(4*k-2)^(n-1) : ℕ):ℝ) -
       ((9*(4*k-2)^n + 8*n*(4*k-4)^(n-1) : ℕ):ℝ))/stepDen k n := by
  have a := zero_count k n 1 4 hk (by decide) (by decide)
  have b := zero_count k n 2 4 hk (by decide) (by decide)
  have c := zero_count k n 4 4 hk (by decide) (by decide)
  have e := one_count (2*k) n 2 (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_mul] at a b c e
  rw [show (2:ℝ)/(4*k)=1/k/2 by ring] at b
  rw [show (4:ℝ)/(4*k)=1/k by field_simp] at c
  rw [show (1:ℝ)/(2*k)=1/k/2 by ring,show 2*(2*k)=4*k by ring,
    show (2:ℝ)*(2*k)=4*k by ring] at e
  unfold increment base
  rw [show (1:ℝ)/k/2/2=1/(4*k) by ring,a,b,c,e,one_count k n 4 hk (by decide)]
  unfold stepDen
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem step_eq (d n : ℕ) :
    (stepNum (2^d) n : ℝ)/stepDen (2^d) n = increment (1/2^d) n := by
  have e := step_formula (2^d) n (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
  exact sub_cast (by unfold stepDen; positivity) (increment_pos _ _) e

end Shannon.Layer.Active.Short
