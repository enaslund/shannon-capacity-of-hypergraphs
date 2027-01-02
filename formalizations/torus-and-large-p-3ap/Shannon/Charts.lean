module

public import Shannon.Transfer

@[expose] public section

/-!
# Checking rounded transfer matrices

Number the states from 0 to N−1. Only two rounded affine functions
need to be specified. The upper bounds in `Row` give simultaneous
rounding for three ordinary children by integrality. On a first carry
the three child indices add to P exactly.
-/

namespace Shannon.Signed
open Finset

structure Chart where
  k : ℕ
  d : ℕ
  C : ℕ
  A : ℕ
  P : ℕ
  cap : ℕ
  N : ℕ

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

lemma total_eq (f : ℕ → ℕ) (n) : total f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ,ih]

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allN f n && f n

lemma allN_true (f : ℕ → Bool) {n} (h : allN f n) : ∀ i < n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [allN,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact ih h.1 _ h'
    · exact h.2

namespace Chart
variable (s : Chart)

def m := 2*s.k+1
def U := 10000*s.d

def J (i : ℕ) :=
  min (s.k+(s.k+1)/2) (((3*s.k+1)*s.U+3*s.A*i-1-s.A*s.P)/(3*s.U))

def T (i : ℕ) :=
  min s.cap (((2*s.k*s.d+s.P+1)*10000+3*s.C*i-1-s.C*s.P)/30000)

def dest (i j : ℕ) : ℕ :=
  if s.k+j < s.J i then s.P+s.m*s.d+2*j*s.d-2*s.T i else s.T i-j*s.d

/-- Price numerator at denominator 10¹⁰. -/
def price (m : ℕ) : ℕ :=
  5805185349*m + if m%4 = 1 then 2160000000 else 2720000000

def weight (w i : ℕ) := (w >>> (48*i)) % 281474976710656

def act (w i : ℕ) := total (fun j => weight w (s.dest i j)) (s.J i+1)

/-- Untrusted power iteration, only used to supply the argument w. -/
def pack (s : Chart) (f : ℕ → ℕ) := total (fun i => f i <<< (48*i)) s.N

def guess (s : Chart) : ℕ → ℕ
  | 0 => s.pack (fun _ => 1)
  | n+1 => s.pack (s.act (s.guess n))

def rowCheck (w i : ℕ) : Bool :=
  decide (2*s.J i ≤ 3*s.k+1 ∧
    3*s.U*s.J i+s.A*s.P < (3*s.k+1)*s.U+3*s.A*i ∧
    30000*s.T i+s.C*s.P < (2*s.k*s.d+s.P+1)*10000+3*s.C*i ∧
    s.J i*s.d ≤ s.T i ∧
    (s.k < s.J i → 2*s.T i ≤ s.P+s.m*s.d)) &&
  allN (fun j => decide (s.dest i j < s.N)) (s.J i+1) &&
  decide (price s.m * weight w i ≤ 10000000000 * s.act w i)

def check (w : ℕ) : Bool :=
  decide (0 < s.k ∧ 0 < s.d ∧ 0 < s.N ∧ 0 < weight w 0) && allN (s.rowCheck w) s.N

structure Row (w i : ℕ) : Prop where
  bound : 2*s.J i ≤ 3*s.k+1
  Jbound : 3*s.U*s.J i+s.A*s.P < (3*s.k+1)*s.U+3*s.A*i
  Tbound : 30000*s.T i+s.C*s.P < (2*s.k*s.d+s.P+1)*10000+3*s.C*i
  bot : s.J i*s.d ≤ s.T i
  top : s.k < s.J i → 2*s.T i ≤ s.P+s.m*s.d
  closed : ∀ j < s.J i+1, s.dest i j < s.N
  step : price s.m * weight w i ≤ 10000000000 * s.act w i

variable {s} {w : ℕ}

lemma row (h : s.check w) (i : Fin s.N) : s.Row w i := by
  obtain ⟨_,ha⟩ := Bool.and_eq_true_iff.mp h
  have hr := allN_true _ ha i i.isLt
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨a,b,c,d,e⟩,f⟩,g⟩ := hr
  exact ⟨a,b,c,d,e,fun j hj => of_decide_eq_true (allN_true _ f j hj),g⟩

lemma ord (h : s.check w) (i : Fin s.N) (j : Fin (s.J i+1)) (ho : s.J i ≤ s.k+j.val) :
    s.dest i j + j.val*s.d = s.T i := by
  rw [dest,ite_eq_right (not_lt.mpr ho),Nat.sub_add_cancel]
  exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)).trans (row h i).bot

lemma short (h : s.check w) {i j l : Fin s.N} (ht : i.val+j.val+l.val ≤ s.P) :
    s.J i + s.J j + s.J l ≤ 3*s.k := by
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hu : 0 < s.U := Nat.mul_pos (by decide) hh.2.1
  have he := Nat.mul_le_mul_left s.A ht
  by_contra! hn
  have h' := Nat.mul_le_mul_right s.U (Nat.succ_le_of_lt hn)
  nlinarith only [(row h i).Jbound,(row h j).Jbound,(row h l).Jbound,he,h']

def rule (h : s.check w) : Rule s.k (Fin s.N) where
  J i := s.J i
  bound i := (row h i).bound
  next i j := ⟨s.dest i j,(row h i).closed j j.isLt⟩
  Q i j l := i.val+j.val+l.val ≤ s.P
  short := short h
  pass := by
    intro i j l ht a b c he
    have hu := Nat.mul_le_mul_left s.C ht
    have hs : s.T i+s.T j+s.T l ≤ 2*s.k*s.d+s.P := by
      have h₁ := (row h i).Tbound
      have h₂ := (row h j).Tbound
      have h₃ := (row h l).Tbound
      rw [Nat.mul_add,Nat.mul_add] at hu
      simp only [Nat.mul_assoc] at h₁ h₂ h₃ ⊢
      omega
    have hd := congrArg (· * s.d) he
    simp only [Nat.add_mul] at hd
    change s.dest i a + s.dest j b + s.dest l c ≤ s.P
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hj := short h ht
    have e₁ := ord h i a (by omega)
    have e₂ := ord h j b (by omega)
    have e₃ := ord h l c (by omega)
    omega
  carry := by
    intro i a b c he
    change s.dest i a + s.dest i b + s.dest i c ≤ s.P
    have hb := (row h i).bound
    have ha := a.isLt
    have hc := c.isLt
    have e₁ := ord h i a (by omega)
    have e₃ := ord h i c (by omega)
    have hb' : s.k+b.val < s.J i := by omega
    have e₂ := (row h i).top (by omega)
    have hd := congrArg (· * s.d) he
    simp only [Nat.add_mul] at hd
    rw [dest.eq_def s i b,ite_eq_left hb']
    simp only [m,Nat.add_mul] at e₂ ⊢
    omega

theorem bound (h : s.check w) :
    (price s.m : ℝ)/10000000000 ≤ capacity (Shannon.P s.m) := by
  obtain ⟨hk,_,hN,hv⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have : NeZero s.m := ⟨by unfold m; omega⟩
  apply (rule h).growth hk rfl (by positivity) (fun i => weight w i) ⟨⟨0,hN⟩,hv⟩
  intro i
  have he := (row h i).step
  rw [act,total_eq] at he
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (10000000000:ℝ)]
  exact_mod_cast he

end Chart
end Shannon.Signed
