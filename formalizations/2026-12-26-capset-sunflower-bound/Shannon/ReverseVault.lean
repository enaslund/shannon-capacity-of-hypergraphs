module

public import Shannon.LogTangent

@[expose] public section

/-!
# Collecting integer multiplicities

Consecutive digits of a natural number encode the multiplicities of
uses of one or more coefficients. We also retain the mathematical
array and an upper bound for every entry. If the bound permits a carry
the arithmetic reads the original array directly.
-/
namespace Shannon.Reverse
namespace Digits

def width : ℕ := 80
def line : ℕ := width * 16
def limit : ℕ := 2^width

def pack (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range n, f i * (2^b)^i

def get (b a i : ℕ) := (a >>> (b*i)) % 2^b

lemma step (b n : ℕ) (f : ℕ → ℕ) :
    pack b (n+1) f = f 0 + 2^b * pack b n (fun i => f (i+1)) := by
  simp only [pack,Finset.sum_range_succ',Finset.mul_sum,pow_succ,pow_zero,mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

lemma get_pack {b n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^b) {i : ℕ} (hi : i < n) :
    get b (pack b n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have d := h 0 (by omega)
    unfold get
    rw [Nat.shiftRight_eq_div_pow,pow_mul,step]
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt d]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt d,zero_add]
      have u := ih (f := fun k => f (k+1)) (fun k hk => h _ (by omega)) (i := i) (by omega)
      simpa only [get,Nat.shiftRight_eq_div_pow,pow_mul] using u

lemma pack_lt {b n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^b) :
    pack b n f < 2^(b*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have q := ih (f := fun k => f (k+1)) (fun k hk => h _ (by omega))
    rw [step,mul_add,mul_one,pow_add,mul_comm (2^(b*n))]
    refine lt_of_lt_of_le (Nat.add_lt_add_right (h 0 (by omega)) _) ?_
    rw [add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ q

lemma fresh (b n : ℕ) : pack b n (fun _ => 0) = 0 := by simp [pack]

lemma pack_add {b n : ℕ} {f g : ℕ → ℕ} {i a : ℕ} (hi : i < n)
    (e : g i = f i + a) (h : ∀ j ≠ i, g j = f j) :
    pack b n g = pack b n f + (a <<< (b*i)) := by
  rw [Nat.shiftLeft_eq,pow_mul]
  have k : (∑ j ∈ Finset.range n, if i = j then a * (2^b)^i else 0) = a * (2^b)^i :=
    by simp [hi]
  rw [← k]
  unfold pack
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases z : i = j
  · subst j; simp [e,add_mul]
  · simp [z,h j (Ne.symm z)]

lemma shift_line (n i k : ℕ) :
    ((n <<< (width*k)) <<< (line*i)) = n <<< (line*i+width*k) := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_add,mul_assoc,
    mul_comm (2^(width*k))]

end Digits

open Digits

/-- A column of multiplicities, with a compact representation and a
uniform bound. The fallback case allows arbitrary program input. -/
structure Column (n : ℕ) where
  exacts : ℕ → ℕ
  data : ℕ
  high : ℕ
  bounded : ∀ i, exacts i ≤ high
  spec : data = pack width n exacts

namespace Column
variable {n : ℕ}

def zero : Column n := ⟨fun _ => 0,0,0,fun _ => le_rfl,(fresh _ _).symm⟩

def add (p : Column n) (i a : ℕ) : Column n :=
  if h : i < n then
    ⟨fun j => if i = j then p.exacts i + a else p.exacts j,
     p.data + (a <<< (width*i)),p.high+a,by
        intro j
        split
        · exact Nat.add_le_add_right (p.bounded _) _
        · exact (p.bounded _).trans (Nat.le_add_right _ _),by
        rw [p.spec]
        symm
        apply pack_add h
        · simp
        · intro j hj; simp [Ne.symm hj]⟩
  else p

def read (p : Column n) (i : ℕ) := if p.high < limit then get width p.data i else p.exacts i

lemma read_eq (p : Column n) {i : ℕ} (hi : i < n) : p.read i = p.exacts i := by
  unfold read
  split
  next h =>
    rw [p.spec]
    exact get_pack (fun k _ => (p.bounded k).trans_lt h) hi
  · rfl

lemma add_eq (p : Column n) {i : ℕ} (hi : i < n) (a j : ℕ) :
    (p.add i a).exacts j = if i = j then p.exacts i + a else p.exacts j := by
  simp only [add,hi,dite_true]

end Column

/-- A row contains room for sixteen simultaneous coefficient uses. -/
def encode (f : ℕ → ℕ) := pack width 16 f

structure Vault where
  rows : ℕ → ℕ → ℕ
  data : ℕ
  high : ℕ
  bounded : ∀ i k, rows i k ≤ high
  spec : data = pack line (2^16) (fun i => encode (rows i))

namespace Vault

def zero : Vault :=
  ⟨fun _ _ => 0,0,0,fun _ _ => le_rfl,by simp [encode,pack]⟩

def add (p : Vault) (i k n : ℕ) : Vault :=
  if h : i < 2^16 ∧ k < 16 then
    ⟨fun j r => if i = j ∧ k = r then p.rows i k+n else p.rows j r,
     p.data + (n <<< (line*i+width*k)),p.high+n,by
       intro j r
       split
       · exact Nat.add_le_add_right (p.bounded _ _) _
       · exact (p.bounded _ _).trans (Nat.le_add_right _ _),by
       rw [p.spec,← shift_line]
       symm
       apply pack_add h.1
       · unfold encode
         apply pack_add h.2
         · simp
         · intro j hj; simp [Ne.symm hj]
       · intro j hj; simp [Ne.symm hj]⟩
  else p

def slice (p : Vault) (i : ℕ) :=
  if p.high < limit then get line p.data i else encode (p.rows i)

lemma slice_eq (p : Vault) {i : ℕ} (hi : i < 2^16) : p.slice i = encode (p.rows i) := by
  unfold slice
  split
  next h =>
    rw [p.spec]
    exact get_pack (fun j _ => pack_lt (fun l _ => (p.bounded j l).trans_lt h)) hi
  · rfl

def clear (p : Vault) (i : ℕ) : Vault :=
  if h : i < 2^16 then
    ⟨fun j => if i = j then fun _ => 0 else p.rows j,
     p.data - (p.slice i <<< (line*i)),p.high,by
       intro j r
       split
       · exact Nat.zero_le _
       · exact p.bounded _ _,by
       rw [p.spec,p.slice_eq h]
       apply Nat.sub_eq_of_eq_add
       apply pack_add h
       · simp [encode,fresh]
       · intro j hj; simp [Ne.symm hj]⟩
  else p

def fetch (p : Vault) (i k : ℕ) :=
  if p.high < limit then get width (get line p.data i) k else p.rows i k

lemma fetch_eq (p : Vault) {i k : ℕ} (hi : i < 2^16) (hk : k < 16) :
    p.fetch i k = p.rows i k := by
  unfold fetch
  split
  next h =>
    have h₁ := p.slice_eq hi
    simp only [slice,h,ite_true] at h₁
    rw [h₁]
    exact get_pack (fun j _ => (p.bounded i j).trans_lt h) hk
  · rfl

lemma add_eq (p : Vault) {i k : ℕ} (hi : i < 2^16) (hk : k < 16) (a j r : ℕ) :
    (p.add i k a).rows j r = if i = j ∧ k = r then p.rows i k + a else p.rows j r := by
  simp only [add,hi,hk,and_self,dite_true]

lemma clear_eq (p : Vault) {i : ℕ} (hi : i < 2^16) (j : ℕ) :
    (p.clear i).rows j = if i = j then fun _ => 0 else p.rows j := by
  simp only [clear,hi,dite_true]

end Vault
end Shannon.Reverse
