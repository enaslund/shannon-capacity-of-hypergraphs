module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.Ring

/-!
# Exact balance of linear forms

One base-2^768 digit records each of the 47 states and 4 parameters.
We bound every digit by four times the total flow, and check that this
is below the base. Equal packed integers then give equal linear forms.
-/

@[expose] public section
namespace Shannon.F11.Flow

def radix : ℕ := 2 ^ 768

def stamp (d i : ℕ) := if i < d then radix^i else 0

def encoding (d : ℕ) (s : List ℕ) := (s.map (stamp d)).sum

def pack (n : ℕ) (c : ℕ → ℕ) := ∑ i ∈ Finset.range n, c i * radix^i

private lemma unpack {c : ℕ → ℕ} {n : ℕ} (h : c 0 < radix) :
    pack (n+1) c % radix = c 0 ∧
    pack (n+1) c / radix = pack n (fun i => c (i+1)) := by
  have e : pack (n+1) c = c 0 + radix * pack n (fun i => c (i+1)) := by
    simp only [pack,Finset.sum_range_succ',Finset.mul_sum,pow_succ,pow_zero,mul_one]
    rw [add_comm]
    refine congrArg (c 0 + ·) ?_
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (by decide +kernel),
    Nat.div_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

private lemma unique {a b : ℕ → ℕ} {n : ℕ} (ha : ∀ i < n, a i < radix)
    (hb : ∀ i < n, b i < radix) (e : pack n a = pack n b) : ∀ i < n, a i = b i := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have h := unpack (n := n) (ha 0 (Nat.zero_lt_succ _))
    have k := unpack (n := n) (hb 0 (Nat.zero_lt_succ _))
    rw [e] at h
    rintro (_ | i) hi
    · exact h.1.symm.trans k.1
    · exact ih (a := fun j => a (j+1)) (b := fun j => b (j+1))
        (fun j hj => ha _ (Nat.succ_lt_succ hj)) (fun j hj => hb _ (Nat.succ_lt_succ hj))
        (h.2.symm.trans k.2) i (Nat.lt_of_succ_lt_succ hi)

/-- The number z encodes a linear form with coefficients at most m.
At the values x its result is v. -/
def Represents (d : ℕ) (x : ℕ → ℝ) (m z : ℕ) (v : ℝ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i < d, c i ≤ m) ∧ z = pack d c ∧
    v = ∑ i ∈ Finset.range d, (c i : ℝ) * x i

namespace Represents
variable {d : ℕ} {x : ℕ → ℝ} {m n z t : ℕ} {u v : ℝ}

lemma eq (a : Represents d x m z u) (b : Represents d x m t v) (hm : m < radix)
    (e : z = t) : u = v := by
  obtain ⟨c,hc,rfl,rfl⟩ := a
  obtain ⟨w,hd,rfl,rfl⟩ := b
  have h := unique (fun i hi => (hc i hi).trans_lt hm) (fun i hi => (hd i hi).trans_lt hm) e
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

lemma zero : Represents d x 0 0 0 :=
  ⟨fun _ => 0,by simp [pack]⟩

lemma add (a : Represents d x m z u) (b : Represents d x n t v) :
    Represents d x (m+n) (z+t) (u+v) := by
  obtain ⟨c,hc,rfl,rfl⟩ := a
  obtain ⟨w,hd,rfl,rfl⟩ := b
  exact ⟨fun i => c i + w i,fun i hi => Nat.add_le_add (hc i hi) (hd i hi),
    by simp [pack,add_mul,Finset.sum_add_distrib]⟩

lemma mul (a : Represents d x m z u) (k : ℕ) :
    Represents d x (k*m) (k*z) (k*u) := by
  obtain ⟨c,hc,rfl,rfl⟩ := a
  exact ⟨fun i => k*c i,fun i hi => Nat.mul_le_mul_left _ (hc i hi),
    by simp [pack,mul_assoc,Finset.mul_sum]⟩

lemma sum {α : Type} {f g : α → ℕ} {h : α → ℝ} {l : List α}
    (a : ∀ i ∈ l, Represents d x (f i) (g i) (h i)) :
    Represents d x (l.map f).sum (l.map g).sum (l.map h).sum := by
  induction l with
  | nil => exact zero
  | cons i l ih => exact (a i List.mem_cons_self).add (ih fun j hj => a j (List.mem_cons_of_mem _ hj))

lemma item (hx : ∀ i, d ≤ i → x i = 0) (i : ℕ) : Represents d x 1 (stamp d i) (x i) := by
  refine ⟨fun j => if j = i then 1 else 0, by intros; dsimp only; split <;> simp, ?_, ?_⟩
  · simp [stamp,pack,ite_mul]
  · by_cases h : i < d
    · simp [ite_mul,h]
    · simp [ite_mul,h,hx _ (le_of_not_gt h)]

lemma word (hx : ∀ i, d ≤ i → x i = 0) {s : List ℕ} (hs : s.length ≤ 4) :
    Represents d x 4 (encoding d s) (s.map x).sum := by
  have h : Represents d x s.length (encoding d s) (s.map x).sum := by
    induction s with
    | nil => exact zero
    | cons i s ih =>
      rw [List.length_cons,add_comm]
      exact (item hx i).add (ih (by simp at hs; omega))
  obtain ⟨c,hc,e⟩ := h
  exact ⟨c,fun i hi => (hc i hi).trans hs,e⟩

end Represents
end Shannon.F11.Flow
