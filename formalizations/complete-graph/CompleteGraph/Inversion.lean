module

public import CompleteGraph.Tests
public import CompleteGraph.Alphabet
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-!
# The two-sided inversion test

Take all injections into a common finite field, and pair the injections
by inversion about the value at the anchor. On each side use the constant,
the injection, and all but two of the point indicators.
-/

noncomputable section
namespace Shannon.Complete.Inversion

open ListPrice Finset

variable {n : ℕ} {R : Type} [Field R]

def turn (z : Fin n) (f : Fin n ↪ R) : Fin n ↪ R where
  toFun i := f z + (f i - f z)⁻¹
  inj' _ _ h := f.injective (sub_left_inj.mp (inv_injective (add_left_cancel h)))

lemma turn_apply (z : Fin n) (f : Fin n ↪ R) (i : Fin n) :
    turn z f i = f z + (f i - f z)⁻¹ := rfl

lemma involution (z : Fin n) : Function.Involutive (turn (R := R) z) := by
  intro f
  ext i
  simp [turn_apply]

def point (z i : Fin n) : R := if i = z then 1 else 0

/-- Omit two lightest point indicators, indexed by a and b. -/
structure Rates (n : ℕ) where
  w : Fin n → ℝ
  a : Fin n
  b : Fin n
  top : ℝ
  r : ℝ
  ne : a ≠ b
  nn : ∀ i, 0 ≤ w i
  bound : ∀ i, w i ≤ top
  small : ∀ z, z = a ∨ z = b → ∀ i, i ≠ a → i ≠ b → w z ≤ w i
  ge : top ≤ r
  pos : 0 < r

namespace Rates
variable (P : Rates n)

def squareSum := (∑ j, P.w j ^ 2) - P.w P.a ^ 2 - P.w P.b ^ 2

def low (i : Fin n) := P.w i ^ 2 / P.r

lemma top_nn : 0 ≤ P.top := (P.nn P.a).trans (P.bound _)

lemma low_nn (i : Fin n) : 0 ≤ P.low i :=
  div_nonneg (sq_nonneg _) P.pos.le

lemma low_le (j : Fin n) : P.low j ≤ P.top := by
  rw [low,div_le_iff₀ P.pos,sq]
  exact mul_le_mul (P.bound _) ((P.bound _).trans P.ge) (P.nn _) P.top_nn

def columns (f : Fin n ↪ R) : ListPrice R (Fin n) where
  Index := Fin n
  vec j := if j = P.a then fun _ => 1 else if j = P.b then f else point j
  price j := if j = P.a then P.r else if j = P.b then P.top else P.low j
  nonneg j := by split_ifs; exact P.pos.le; exact P.top_nn; exact P.low_nn _

variable (f : Fin n ↪ R)

theorem cost : (P.columns f).cost = P.r + P.top + P.squareSum / P.r := by
  have h (j : Fin n) : (P.columns f).price j =
      P.low j + (if j = P.a then P.r-P.low P.a else 0) +
        (if j = P.b then P.top-P.low P.b else 0) := by
    by_cases ha : j = P.a
    · subst j; simp [columns,P.ne]
    by_cases hb : j = P.b
    · subst j; simp [columns,P.ne.symm]
    simp [columns,ha,hb]
  unfold ListPrice.cost
  change (∑ j : Fin n, (P.columns f).price j) = _
  simp only [h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,low,← sum_div,squareSum]
  ring

lemma one_mem : (fun _ => (1:R)) ∈ (P.columns f).space P.r := by
  have h := (P.columns f).mem (j := P.a) (a := P.r) (by simp [columns])
  simpa only [columns,ite_true] using h

lemma linear_mem : (f : Fin n → R) ∈ (P.columns f).space P.top := by
  have h := (P.columns f).mem (j := P.b) (a := P.top) (by simp [columns,P.ne.symm])
  simpa [columns,P.ne.symm] using h

lemma direct {i : Fin n} (ha : i ≠ P.a) (hb : i ≠ P.b) :
    point i ∈ (P.columns f).space (P.low i) := by
  have h := (P.columns f).mem (j := i) (a := P.low i) (by simp [columns,ha,hb])
  simpa [columns,ha,hb] using h

/-- Interpolation is needed only at the two omitted letters.
Every retained point indicator has at least the required price there. -/
lemma interpolate (z : Fin n) (hz : z = P.a ∨ z = P.b) (u : Fin n → R) :
    u ∈ (P.columns f).space (P.low z) := by
  let B := P.columns f
  let m := (u P.a-u P.b)/(f P.a-f P.b)
  have hne : f P.a-f P.b ≠ 0 := sub_ne_zero.mpr (f.injective.ne P.ne)
  let c := u P.b-m*f P.b
  let v (i : Fin n) := u i - (c+m*f i)
  have va : v P.a = 0 := by
    have hm : m*(f P.a-f P.b) = u P.a-u P.b := div_mul_cancel₀ _ hne
    unfold v c
    rw [mul_sub] at hm
    rw [sub_eq_zero]
    exact sub_eq_iff_eq_add.mp hm.symm |>.trans (by ring)
  have vb : v P.b = 0 := by unfold v c; ring
  have hm : (fun i => c+m*f i) ∈ B.space (P.low z) := by
    have hc := B.antitone ((P.low_le z).trans P.ge) (P.one_mem f)
    have hf := B.antitone (P.low_le z) (P.linear_mem f)
    simpa [Pi.add_def,Pi.smul_def] using
      (B.space (P.low z)).add_mem ((B.space _).smul_mem c hc) ((B.space _).smul_mem m hf)
  have hv : v ∈ B.space (P.low z) := by
    have he : v = ∑ j, v j • (point j : Fin n → R) := by
      funext i
      simp [Finset.sum_apply,point]
    rw [he]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases ja : j = P.a
    · rw [ja,va,zero_smul]; exact Submodule.zero_mem _
    by_cases jb : j = P.b
    · rw [jb,vb,zero_smul]; exact Submodule.zero_mem _
    apply Submodule.smul_mem
    have hi : P.low z ≤ P.low j := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (P.nn z) (P.small z hz j ja jb) _) P.pos.le
    exact B.antitone hi (P.direct f ja jb)
  have he : v + (fun i => c+m*f i) = u := by ext i; simp [v]
  exact he ▸ (B.space (P.low z)).add_mem hv hm

lemma point_mem (z : Fin n) : point z ∈ (P.columns f).space (P.low z) := by
  by_cases hz : z = P.a ∨ z = P.b
  · exact P.interpolate f z hz _
  · exact P.direct f (not_or.mp hz).1 (not_or.mp hz).2

def constant : Entry (P.columns f) :=
  ⟨fun _ => 1,P.r,P.pos.le,P.one_mem f⟩

def affine (z : Fin n) : Entry (P.columns f) :=
  ⟨fun i => f i - f z,P.top,P.top_nn,by
    let U := (P.columns f).space P.top
    have h := (P.columns f).antitone P.ge (P.one_mem f)
    have hh := U.sub_mem (P.linear_mem f) (U.smul_mem (f z) h)
    simpa [Pi.sub_def, Pi.smul_def] using hh⟩

def unitVec (z : Fin n) : Entry (P.columns f) :=
  ⟨point z,P.low z,P.low_nn _,P.point_mem f z⟩

def shifted (z : Fin n) : Entry (P.columns f) :=
  ⟨fun i => point z i - 1,P.low z,P.low_nn _,by
    exact ((P.columns f).space _).sub_mem (P.point_mem f z)
      ((P.columns f).antitone ((P.low_le z).trans P.ge) (P.one_mem f))⟩

end Rates

variable (f : Fin n ↪ R)

lemma support (x y z : Fin n)
    (h : point z x + (point z y-1) + (f x - f z) * (turn z f y - turn z f z) ≠ 0) :
    K n x y z := by
  by_cases hx : x = z
  · subst x
    by_cases hy : y = z
    · subst y
      exact Complete.diag _
    · simp [point,hy] at h
  by_cases hy : y = z
  · subst y
    simp [point,hx] at h
  by_cases hxy : x = y
  · subst y
    have hne := sub_ne_zero.mpr (f.injective.ne hx)
    simp [point,hx,turn_apply,mul_inv_cancel₀ hne] at h
  exact Or.inr ⟨hxy,hy,Ne.symm hx⟩

namespace Rates

variable (P : Rates n)

def test (f : Fin n ↪ R) (z : Fin n) :
    PairTest (P.columns f) (P.columns (turn z f)) z (P.w z ^ 2) where
  J := Fin 3
  l := ![P.unitVec f z, P.constant f, P.affine f z]
  r := ![P.constant (turn z f), P.shifted (turn z f) z, P.affine (turn z f) z]
  price := by
    intro j
    fin_cases j
    · exact (div_mul_cancel₀ _ P.pos.ne').ge
    · exact (mul_div_cancel₀ _ P.pos.ne').ge
    · exact (pow_le_pow_left₀ (P.nn z) (P.bound z) 2).trans_eq (sq _)
  diag := by simp [Fin.sum_univ_succ,unitVec,constant,shifted,affine,point]
  support := by
    intro x y h
    apply support f
    simpa [Fin.sum_univ_succ,unitVec,constant,shifted,affine,add_assoc] using h

variable {ι : Type} [Fintype ι] {d : ℕ}

private def flipAt (w : Fin d → Fin n) : Equiv.Perm (Fin d → Fin n ↪ R) :=
  Function.Involutive.toPerm (fun u i => turn (w i) (u i))
    (fun u => funext fun i => involution (w i) (u i))

/-- The two-sided argument bounds every finite weighted code without a prefactor. -/
theorem mass_le (R : Type) [Field R] [Fintype R] [Nonempty (Fin n ↪ R)]
    {w : ι → Fin d → Fin n} (hw : IsCode (K n) w) :
    ∑ x, ∏ i, P.w (w x i) ≤ (P.r+P.top+P.squareSum/P.r)^d := by
  classical
  let U := Fin d → Fin n ↪ R
  let D (u : U) := (words (fun i => P.columns (u i)) w).pivots
  have total (u : U) : ∑ x, (D u).pay x ≤ (P.r+P.top+P.squareSum/P.r)^d := by
    refine (D u).total.trans_eq ?_
    rw [cost_words]
    simp [cost]
  let m (x : ι) := ∏ i, P.w (w x i)
  have per (x : ι) : (Fintype.card U : ℝ)*m x ≤ ∑ u : U, (D u).pay x := by
    let τ : Equiv.Perm U := flipAt (w x)
    have h (u : U) : 2*m x ≤ (D u).pay x + (D (τ u)).pay x := by
      have hp : (m x)^2 ≤ (D u).pay x * (D (τ u)).pay x := by
        have k := pay_pair_at hw x (t := fun i => P.w (w x i) ^ 2) (fun _ => sq_nonneg _)
          (fun i => P.test (u i) (w x i))
        rw [prod_pow] at k
        exact k
      have hq := add_nonneg ((D u).nonneg x) ((D (τ u)).nonneg x)
      nlinarith [sq_nonneg ((D u).pay x - (D (τ u)).pay x)]
    have he := sum_le_sum (s := univ) (fun i _ => h i)
    rw [sum_add_distrib,Equiv.sum_comp τ (fun u => (D u).pay x)] at he
    simp only [sum_const,card_univ,nsmul_eq_mul] at he
    linarith
  have hs := sum_le_sum (s := univ) (fun x _ => per x)
  rw [sum_comm,← mul_sum] at hs
  have hh := hs.trans (sum_le_sum fun u _ => total u)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr Fintype.card_pos)

theorem upper (h : P.squareSum = P.r^2) : kWeighted P.w ≤ P.top + 2*P.r := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes n
  have : Fact p.Prime := ⟨hpr⟩
  have : Nonempty (Fin n ↪ ZMod p) := Function.Embedding.nonempty_of_card_le
    (by simpa [ZMod.card] using hp)
  apply weighted_le_of_bound P.nn (by linarith only [P.pos,P.top_nn])
  intro d _ ι _ w hw
  have m := P.mass_le (ZMod p) hw
  have e : P.r + P.top + P.squareSum / P.r = P.top + 2*P.r := by
    rw [h,sq, mul_div_cancel_right₀ _ P.pos.ne']
    ring
  rwa [e] at m

end Rates
end Shannon.Complete.Inversion
namespace Shannon.Complete
open Finset

/-- The two-sided bound with nonnegative weights in increasing order.
The square root contains the sum of squares after deleting two minima. -/
theorem square_root_weighted {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Monotone w) :
    kWeighted w ≤ w ⟨n-1,by omega⟩ +
      2*Real.sqrt ((∑ i, w i^2) - w ⟨0,by omega⟩^2 - w ⟨1,by omega⟩^2) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨n-1,by omega⟩
  have ha : a ≠ b := by simp [a,b]
  have za : z ≠ a := by simp [z,a]; omega
  have zb : z ≠ b := by simp [z,b]; omega
  let S := (∑ i, w i^2) - w a^2 - w b^2
  have he : S = ∑ i ∈ (univ.erase a).erase b, w i^2 := by
    have h₁ := sum_erase_add univ (fun i => w i^2) (mem_univ a)
    have h₂ := sum_erase_add (univ.erase a) (fun i => w i^2) (show b ∈ univ.erase a by
      simp [ha.symm])
    unfold S
    linarith only [h₁,h₂]
  have hu : w z^2 ≤ S := by
    rw [he]
    exact single_le_sum (f := fun i => w i^2) (fun _ _ => sq_nonneg _) (by simp [za,zb])
  have htop (i : Fin n) : w i ≤ w z := hs (by change i.val ≤ n-1; omega)
  have hz := (Real.sqrt_sq (hw z)).ge.trans (Real.sqrt_le_sqrt hu)
  by_cases h : ∃ i, 0 < w i
  · have p := h.choose_spec.trans_le (htop _)
    have small (x : Fin n) (e : x = a ∨ x = b) (i : Fin n) (ia : i ≠ a) (ib : i ≠ b) :
        w x ≤ w i := by
      apply hs
      have hi : i.val ≠ 0 := fun k => ia (Fin.ext k)
      have hj : i.val ≠ 1 := fun k => ib (Fin.ext k)
      rcases e with rfl|rfl <;> simp [a,b,Fin.le_def]; omega
    let P : Inversion.Rates n := ⟨w,a,b,w z,Real.sqrt S,ha,hw,htop,small,hz,p.trans_le hz⟩
    exact P.upper (Real.sq_sqrt ((sq_nonneg _).trans hu)).symm
  · rw [weighted_zero h]
    exact add_nonneg (hw _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem square_root {n : ℕ} (hn : 3 ≤ n) : k n ≤ 1 + 2*Real.sqrt (n-2) := by
  have : NeZero n := ⟨by omega⟩
  have h := square_root_weighted hn (fun _ => 1) (fun _ => zero_le_one) monotone_const
  rw [weighted_one] at h
  simpa [show (n:ℝ)-1-1 = n-2 by ring] using h

end Shannon.Complete
