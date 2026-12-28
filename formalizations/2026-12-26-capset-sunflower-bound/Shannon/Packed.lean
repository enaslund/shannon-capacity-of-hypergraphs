module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Packing the coefficients of a linear form

Two natural numbers encode the positive and negative coefficients, with
one base-2¹⁷⁶ digit per variable. Addition and multiplication by a scalar
act directly on the integers. A mixing step uses weights with denominator
2⁸⁸ and extracts the high half of each digit. The bound on the digits
is checked before each extraction, and again at the final comparison.
-/

namespace Shannon.Tangent

def scale : ℕ := 10^20
def radius : ℕ := 30
/-- Number of coordinates in the largest of the three certificates. -/
@[irreducible] def slots : ℕ := 1412
def denom : ℕ := 2^88
def radix : ℕ := 2^176

def Bounded (x : ℕ → ℝ) := ∀ i, |x i| ≤ (radius : ℝ)

structure Terms where
  pos : ℕ
  neg : ℕ
  top : ℕ

def zero : Terms := ⟨0,0,0⟩
def merge (a b : Terms) : Terms := ⟨a.pos+b.pos,a.neg+b.neg,a.top+b.top⟩
def times (n : ℕ) (a : Terms) : Terms := ⟨n*a.pos,n*a.neg,n*a.top⟩

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => denom-1 + radix*mask n

def weighted (a b x y : ℕ) := denom*a/(a+b)*x + denom*b/(a+b)*y

/-- For deep products the maximum of the two input bounds is too
loose. Apply the same weighted average to their digit bounds. -/
def combine (a b : ℕ) (p q : Terms) : Terms :=
  ⟨(weighted a b p.pos q.pos / denom) &&& mask slots,
   (weighted a b p.neg q.neg / denom) &&& mask slots, weighted a b p.top q.top / denom⟩

def residueN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => (a%radix-b%radix) + (b%radix-a%radix) + residueN n (a/radix) (b/radix)

def residue (p : Terms) := residueN slots p.pos p.neg

abbrev Digits := ℕ → ℕ

def pack (n : ℕ) (f : Digits) := ∑ i ∈ Finset.range n, f i * radix^i

private theorem pack_step (n : ℕ) (f : Digits) :
    pack (n+1) f = f 0 + radix * pack n (fun i => f (i+1)) := by
  simp only [pack,Finset.sum_range_succ',Finset.mul_sum,pow_succ,pow_zero,mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

private theorem digit {f : Digits} (n : ℕ) (h : f 0 < radix) :
    pack (n+1) f % radix = f 0 ∧ pack (n+1) f / radix = pack n (fun i => f (i+1)) := by
  rw [pack_step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

private theorem mask_digit (n : ℕ) :
    mask (n+1) % radix = denom-1 ∧ mask (n+1) / radix = mask n := by
  rw [mask,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by decide),
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by decide),zero_add]
  exact ⟨rfl,rfl⟩

/-- Extract the high half of each occupied digit. -/
private theorem high (n : ℕ) (f : Digits) (h : ∀ i < n, f i < radix) :
    (pack n f / denom) &&& mask n = pack n (fun i => f i / denom) := by
  induction n generalizing f with
  | zero => simp [mask,pack]
  | succ n ih =>
    have d := digit n (h 0 (Nat.zero_lt_succ _))
    have m := mask_digit n
    let p := pack (n+1) f
    have lo : (p / denom &&& mask (n+1)) % radix = f 0 / denom := by
      rw [show ∀ a b : ℕ, (a &&& b) % radix = a % radix &&& b % radix from
        fun _ _ => Nat.and_mod_two_pow,m.1]
      rw [show ∀ a : ℕ, a &&& (denom-1) = a % denom from
        fun _ => Nat.and_two_pow_sub_one_eq_mod _ _]
      rw [Nat.mod_mod_of_dvd _ (by change denom ∣ denom*denom; exact dvd_mul_right _ _),
        ← Nat.mod_mul_right_div_self,show denom*denom = radix by decide]
      exact congrArg (· / denom) d.1
    have hi : (p / denom &&& mask (n+1)) / radix =
        pack n (fun i => f (i+1) / denom) := by
      rw [show ∀ a b : ℕ, (a &&& b) / radix = a / radix &&& b / radix from
        fun _ _ => Nat.and_div_two_pow,m.2,Nat.div_div_eq_div_mul,mul_comm denom,
        ← Nat.div_div_eq_div_mul]
      unfold p
      rw [d.2]
      exact ih _ (fun i hi => h (i+1) (by omega))
    rw [← Nat.mod_add_div (p / denom &&& mask (n+1)) radix,lo,hi,pack_step n (fun i => f i / denom)]

private theorem pack_add (a b : Digits) :
    pack slots a + pack slots b = pack slots (fun i => a i + b i) := by
  simp only [pack,add_mul,Finset.sum_add_distrib]

private theorem pack_times (n : ℕ) (a : Digits) :
    n * pack slots a = pack slots (fun i => n*a i) := by
  simp only [pack,mul_assoc,Finset.mul_sum]

private theorem weighted_le {a b x y h : ℕ} (hx : x ≤ h) (hy : y ≤ h) :
    weighted a b x y ≤ denom*h := by
  unfold weighted
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)).trans ?_
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  apply Nat.div_add_div_le_add_div.trans
  rw [← mul_add]
  exact Nat.div_le_of_le_mul (by rw [mul_comm])

private theorem packed_average (a b : ℕ) {f g : Digits} {h : ℕ}
    (hf : ∀ i < slots, f i ≤ h) (hg : ∀ i < slots, g i ≤ h) (hh : h < denom) :
    weighted a b (pack slots f) (pack slots g) / denom &&& mask slots =
      pack slots (fun i => weighted a b (f i) (g i) / denom) := by
  unfold weighted
  rw [pack_times,pack_times,pack_add]
  apply high
  intro i hi
  exact (weighted_le (a := a) (b := b) (hf i hi) (hg i hi)).trans_lt
    ((Nat.mul_lt_mul_of_pos_left hh (by decide)).trans_eq (by decide))

noncomputable section

def dot (x : ℕ → ℝ) (f g : Digits) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ((f i:ℝ) - g i) * x i

/-- The coordinates of the two integers realize the given linear form.
The bound is kept separately so we can still reason about a sum before
we have checked the size of its digits. -/
def Meaning (x : ℕ → ℝ) (p : Terms) (v : ℝ) : Prop :=
  ∃ f g : Digits, p.pos = pack slots f ∧ p.neg = pack slots g ∧
    (∀ i < slots, f i ≤ p.top ∧ g i ≤ p.top) ∧ v = dot x f g slots

variable {x : ℕ → ℝ} {p q : Terms} {v w : ℝ}

lemma meaning_zero : Meaning x zero 0 := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_,?_⟩ <;> simp [zero,pack,dot]

private lemma pulse {i : ℕ} (hi : i < slots) :
    pack slots (fun j => if j = i then scale else 0) = scale*radix^i := by
  simp [pack,ite_mul,hi]

lemma meaning_direct {i : ℕ} (hi : i < slots) :
    Meaning x ⟨scale*radix^i,0,scale⟩ (scale*x i) := by
  refine ⟨_,fun _ => 0,(pulse hi).symm,?_,?_,?_⟩
  · simp [pack]
  · intro j _
    split <;> simp
  · simp [dot,ite_mul,hi]

lemma meaning_inverse {i : ℕ} (hi : i < slots) :
    Meaning x ⟨0,scale*radix^i,scale⟩ (-(scale:ℝ)*x i) := by
  refine ⟨fun _ => 0,_,?_,(pulse hi).symm,?_,?_⟩
  · simp [pack]
  · intro j _
    split <;> simp
  · simp [dot,ite_mul,hi]

lemma Meaning.merge (hp : Meaning x p v) (hq : Meaning x q w) :
    Meaning x (merge p q) (v+w) := by
  obtain ⟨f,g,hf,hg,h,rfl⟩ := hp
  obtain ⟨a,b,ha,hb,k,rfl⟩ := hq
  refine ⟨fun i => f i + a i,fun i => g i + b i,?_,?_,?_,?_⟩
  · simp only [Tangent.merge,hf,ha,pack_add]
  · simp only [Tangent.merge,hg,hb,pack_add]
  · intro i hi
    exact ⟨Nat.add_le_add (h i hi).1 (k i hi).1,Nat.add_le_add (h i hi).2 (k i hi).2⟩
  · rw [dot,dot,dot,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    push_cast
    ring

lemma Meaning.times (hp : Meaning x p v) (n : ℕ) :
    Meaning x (times n p) (n*v) := by
  obtain ⟨f,g,hf,hg,h,rfl⟩ := hp
  refine ⟨fun i => n*f i,fun i => n*g i,?_,?_,?_,?_⟩
  · simp only [Tangent.times,hf,pack_times]
  · simp only [Tangent.times,hg,pack_times]
  · intro i hi
    exact ⟨Nat.mul_le_mul_left _ (h i hi).1,Nat.mul_le_mul_left _ (h i hi).2⟩
  · rw [dot,dot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    push_cast
    ring

private theorem round_bound {n : ℕ} (hn : 0 < n) (a : ℕ) :
    0 ≤ (a:ℝ) - n * (↑(a/n):ℝ) ∧ (a:ℝ) - n * (↑(a/n):ℝ) ≤ n := by
  have h : (n:ℝ) * ↑(a/n) ≤ a := by exact_mod_cast Nat.mul_div_le a n
  have h' : (a:ℝ) < n * ((↑(a/n):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ a hn
  constructor <;> linarith

/-- Rounding two weights and then the output loses at most three units. -/
private lemma mix_error {a b i j : ℕ} (hab : 0 < a+b) (hi : i < denom) (hj : j < denom) :
    let r := (a:ℝ)*i + b*j - ((a:ℝ)+b)*↑(weighted a b i j / denom)
    0 ≤ r ∧ r ≤ 3*((a:ℝ)+b) := by
  have d : (0:ℝ) < denom := by exact_mod_cast (by decide : 0 < denom)
  have e₁ := round_bound hab (denom*a)
  have e₂ := round_bound hab (denom*b)
  have e₃ := round_bound (by decide : 0 < denom) (weighted a b i j)
  simp only [Nat.cast_add,Nat.cast_mul,weighted] at e₁ e₂ e₃
  have x : (i:ℝ) ≤ denom := by exact_mod_cast hi.le
  have y : (j:ℝ) ≤ denom := by exact_mod_cast hj.le
  dsimp only [weighted]
  constructor
  · apply le_of_mul_le_mul_left _ d
    linarith only [mul_nonneg e₁.1 (Nat.cast_nonneg (α := ℝ) i),
      mul_nonneg e₂.1 (Nat.cast_nonneg (α := ℝ) j),
      mul_nonneg (by positivity : 0 ≤ (a:ℝ)+b) e₃.1]
  · apply le_of_mul_le_mul_left _ d
    linarith only [mul_le_mul e₁.2 x (by positivity) (by positivity),
      mul_le_mul e₂.2 y (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left e₃.2 (by positivity : 0 ≤ (a:ℝ)+b)]

def allowance := 3*radius*slots

variable (hx : Bounded x)

include hx in
lemma Meaning.combine (hp : Meaning x p v) (hq : Meaning x q w)
    (h : max p.top q.top < denom) {a b : ℕ} (hab : 0 < a+b) :
    ∃ z, Meaning x (combine a b p q) z ∧
      ((a:ℝ)+b) * (z - allowance) ≤ a*v + b*w := by
  obtain ⟨f,g,hf,hg,hp',rfl⟩ := hp
  obtain ⟨u,t,hu,ht,hq',rfl⟩ := hq
  let m := max p.top q.top
  have l (i) (hi : i < slots) : f i ≤ m ∧ g i ≤ m :=
    ⟨(hp' i hi).1.trans (le_max_left _ _),(hp' i hi).2.trans (le_max_left _ _)⟩
  have r (i) (hi : i < slots) : u i ≤ m ∧ t i ≤ m :=
    ⟨(hq' i hi).1.trans (le_max_right _ _),(hq' i hi).2.trans (le_max_right _ _)⟩
  let F (i) := weighted a b (f i) (u i) / denom
  let G (i) := weighted a b (g i) (t i) / denom
  refine ⟨dot x F G slots,⟨F,G,?_,?_,?_,rfl⟩,?_⟩
  · simp only [Tangent.combine,hf,hu]
    exact packed_average _ _ (fun i hi => (l i hi).1) (fun i hi => (r i hi).1) h
  · simp only [Tangent.combine,hg,ht]
    exact packed_average _ _ (fun i hi => (l i hi).2) (fun i hi => (r i hi).2) h
  · intro i hi
    have hmono {u v : ℕ} (hu : u ≤ p.top) (hv : v ≤ q.top) :
        weighted a b u v / denom ≤ weighted a b p.top q.top / denom :=
      Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv))
    exact ⟨hmono (hp' i hi).1 (hq' i hi).1,hmono (hp' i hi).2 (hq' i hi).2⟩
  · have e : (allowance:ℝ) = ∑ _ ∈ Finset.range slots, (3:ℝ)*radius := by
      simp [allowance,mul_comm]
    rw [e,dot,dot,dot,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have e₁ := mix_error hab ((l i hi).1.trans_lt h) ((r i hi).1.trans_lt h)
    have e₂ := mix_error hab ((l i hi).2.trans_lt h) ((r i hi).2.trans_lt h)
    have d : |((a:ℝ)*f i + b*u i - ((a:ℝ)+b)*F i) -
        ((a:ℝ)*g i + b*t i - ((a:ℝ)+b)*G i)| ≤ 3*((a:ℝ)+b) := by
      unfold F G
      rw [abs_le]
      constructor <;> linarith only [e₁.1,e₁.2,e₂.1,e₂.2]
    have k := (abs_mul _ (x i)).trans_le (mul_le_mul d (hx i) (abs_nonneg _)
      (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    linarith only [(abs_le.mp k).1]

private theorem residue_sum (n : ℕ) (f g : Digits)
    (hf : ∀ i < n, f i < radix) (hg : ∀ i < n, g i < radix) :
    residueN n (pack n f) (pack n g) =
      ∑ i ∈ Finset.range n, ((f i-g i)+(g i-f i)) := by
  induction n generalizing f g with
  | zero => simp [residueN]
  | succ n ih =>
    have d := digit n (hf 0 (by omega))
    have e := digit n (hg 0 (by omega))
    rw [residueN,d.1,d.2,e.1,e.2,ih _ _ (fun i hi => hf (i+1) (by omega))
      (fun i hi => hg (i+1) (by omega)),Finset.sum_range_succ',add_comm]

include hx in
lemma Meaning.residue_bound (hp : Meaning x p v) (h : p.top < radix) :
    -((radius:ℝ)*residue p) ≤ v := by
  obtain ⟨f,g,hf,hg,e,rfl⟩ := hp
  rw [residue,hf,hg,residue_sum _ _ _ (fun i hi => (e i hi).1.trans_lt h)
    (fun i hi => (e i hi).2.trans_lt h),Nat.cast_sum,Finset.mul_sum,← Finset.sum_neg_distrib,dot]
  apply Finset.sum_le_sum
  intro i _
  have k (a b : ℕ) : |(a:ℝ) - b| ≤ (↑(a-b):ℝ) + ↑(b-a) := by
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,abs_sub_comm,
        abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h,
        abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]
  have m := (abs_mul _ (x i)).trans_le (mul_le_mul (k (f i) (g i)) (hx i) (abs_nonneg _)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  rw [Nat.cast_add,mul_comm]
  exact (abs_le.mp m).1

end
end Shannon.Tangent
