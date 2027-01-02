module

public import SevaLev.Codes

/-!
# Testing a family of masks on twelve points

A set bit means a doubled letter. Store a family in a natural number
with bit z recording membership of mask z. For fixed x, start with
all possible third masks and update one position at a time. If a bit
of x is clear the other two bits must agree. If it is set at least
one of the other two must be set. The result contains every possible
second mask.
-/

@[expose] public section
namespace Shannon.Lev

/-- The three pairwise unions agree precisely when no bit occurs once. -/
def Reads (x y z : ℕ) : Prop := x ||| y = y ||| z ∧ y ||| z = z ||| x

instance (x y z) : Decidable (Reads x y z) := by unfold Reads; infer_instance

lemma Reads.rot {x y z} (h : Reads x y z) : Reads y z x := ⟨h.2, (h.1.trans h.2).symm⟩

def Independent (l : List ℕ) : Prop :=
  l.Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, Reads x y z → x = y ∧ y = z

instance (l) : Decidable (Independent l) := by unfold Independent; infer_instance

namespace Masks

/-- Bit set of the subsets of the first n bits of u. -/
def subsets (u : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let c := subsets u n
    if (u >>> n) % 2 == 1 then c ||| (c <<< (2^n)) else c

def bits : List ℕ → ℕ
  | [] => 0
  | x :: l => (1 <<< x) ||| bits l

lemma bit_mem {x : ℕ} {l : List ℕ} (h : x ∈ l) : (bits l).testBit x = true := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [bits, Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl|h
    · simp [Nat.testBit_shiftLeft]
    · simp [ih h]

private lemma bit_mod (x n : ℕ) :
    x % 2^(n+1) = x % 2^n + if x.testBit n then 2^n else 0 := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^n) with h|h <;> simp [h]

private lemma subsets_bit {u v : ℕ} (h : ∀ i, v.testBit i = true → u.testBit i = true) (n : ℕ) :
    (subsets u n).testBit (v % 2^n) = true := by
  induction n with
  | zero => simp [subsets,Nat.mod_one]
  | succ n ih =>
    rw [subsets, bit_mod]
    by_cases e : v.testBit n = true
    · have a := h n e
      rw [Nat.testBit_eq_decide_div_mod_eq] at a
      simp [e, Nat.shiftRight_eq_div_pow, of_decide_eq_true a, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    · simp [e]
      split <;> simp [Nat.testBit_or, ih]

def mask (i : ℕ) := subsets (4095 ^^^ (2^i)) 12

private lemma guard_low {x i : ℕ} (hx : x < 2^12) (h : x.testBit i = false) :
    (mask i).testBit x = true := by
  rw [mask, ← Nat.mod_eq_of_lt hx]
  apply subsets_bit
  intro j hj
  have e : j < 12 := by
    by_contra! e
    have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) e))
    simp_all
  have g : i ≠ j := by rintro rfl; simp_all
  have d : 4095 = 2^12 - 1 := by decide
  rw [Nat.testBit_xor, d, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  simp [e, g]

/-- In each pair of bits (lo,hi), replace it by (hi,lo OR hi). -/
def flip (i t : ℕ) :=
  let v := (t >>> (2^i)) &&& mask i
  v ||| ((v ||| (t &&& mask i)) <<< (2^i))

def touch (x y : ℕ) : ℕ → ℕ
  | 0 => y
  | i+1 =>
    let t := touch x y i
    if x.testBit i then flip i t else t

private lemma flip_hi {x i t : ℕ} (hx : (mask i).testBit x = true)
    (h : t.testBit (x + 2^i) = true) :
    (flip i t).testBit x = true ∧ (flip i t).testBit (x+2^i) = true := by
  have a : ((t >>> 2^i) &&& mask i).testBit x = true := by
    simp [Nat.testBit_and, Nat.testBit_shiftRight, add_comm (2^i) x, hx, h]
  simp only [flip,Nat.testBit_or,Nat.testBit_shiftLeft, Nat.add_sub_cancel, a,
    Nat.le_add_left,decide_true,Bool.true_or,Bool.true_and, Bool.or_true, and_self]

private lemma flip_lo {x i t : ℕ} (hx : (mask i).testBit x = true)
    (h : t.testBit x = true) : (flip i t).testBit (x+2^i) = true := by
  simp [flip,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,hx,h]

private def splice (y z i : ℕ) := y % 2^i + 2^i * (z / 2^i)

private lemma splice_bit {x y z u : ℕ} (hz : z < 2^12) (h : Reads x y z)
    (hu : u.testBit z = true) (i : ℕ) (hi : i ≤ 12) :
    (touch x u i).testBit (splice y z i) = true := by
  induction i with
  | zero => simpa [touch,splice,Nat.mod_one]
  | succ i ih =>
    let b := y % 2^i + 2^(i+1) * (z / 2^(i+1))
    have hm : y % 2^i < 2^i := Nat.mod_lt _ (by positivity)
    have hb : b < 2^12 := by
      have hw := Nat.pow_dvd_pow 2 hi
      have f : z / 2^(i+1) + 1 ≤ 2^12 / 2^(i+1) := by
        apply Nat.succ_le_of_lt
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        rwa [Nat.div_mul_cancel hw]
      have g := Nat.mul_le_mul_left (2^(i+1)) f
      rw [Nat.mul_div_cancel' hw, mul_add, mul_one] at g
      unfold b
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ i)
      omega
    have gb : (mask i).testBit b = true := by
      apply guard_low hb
      unfold b
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hm]
      simp
    have l : splice y z i = b + if z.testBit i then 2^i else 0 := by
      have e := Nat.mod_add_div z (2^(i+1))
      rw [bit_mod] at e
      have f := Nat.mod_add_div z (2^i)
      unfold splice b
      omega
    have r : splice y z (i+1) = b + if y.testBit i then 2^i else 0 := by
      unfold splice b
      rw [bit_mod]
      omega
    have e := congrArg (fun v : ℕ => v.testBit i) h.1
    have f := congrArg (fun v : ℕ => v.testBit i) h.2
    simp only [Nat.testBit_or] at e f
    specialize ih (by omega)
    rw [l] at ih
    rw [touch,r]
    cases ex : x.testBit i <;> cases ey : y.testBit i <;> cases ez : z.testBit i <;>
      simp [ex,ey,ez] at e f ih ⊢
    · exact ih
    · exact ih
    · exact (flip_hi gb ih).1
    · exact flip_lo gb ih
    · exact (flip_hi gb ih).2

theorem touch_bit {x y z u : ℕ} (hy : y < 2^12) (hz : z < 2^12) (h : Reads x y z)
    (hu : u.testBit z = true) : (touch x u 12).testBit y = true := by
  simpa only [splice, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hz, mul_zero, add_zero] using
    splice_bit hz h hu 12 le_rfl

/-- Only the diagonal may survive intersection with the input family. -/
def independent (l : List ℕ) : Bool :=
  let q := bits l
  l.all fun x => touch x q 12 &&& q == 1 <<< x

theorem independent_ok {l : List ℕ} (hl : ∀ x ∈ l, x < 2^12)
    (hu : l.Nodup) (h : independent l = true) : Independent l := by
  simp only [independent, List.all_eq_true, beq_iff_eq] at h
  have eq {x y z : ℕ} (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) (e : Reads x y z) : x = y := by
    have t := congrArg (fun v : ℕ => v.testBit y) (h x hx)
    rw [Nat.testBit_and, touch_bit (hl _ hy) (hl _ hz) e (bit_mem hz), bit_mem hy,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at t
    exact of_decide_eq_true t.symm
  exact ⟨hu, fun _ hx _ hy _ hz e => ⟨eq hx hy hz e, eq hy hz hx e.rot⟩⟩

end Masks
end Shannon.Lev
