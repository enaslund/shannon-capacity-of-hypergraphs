module

public import F2Corners.Entropy
public import F2Corners.Log

/-!
# Exact histograms from a list of weighted rows

Accumulate the histogram as a single natural number in base 2^32.
Adding a weight to slot k is just a shift and an addition. A bound
on the total weight rules out carries between slots.
-/

@[expose] public section
namespace F2Corners

open scoped Classical
open Fintype Real

variable {J T R : Type}

namespace Histogram

def radix : ℕ := 2^32

def read (t k : ℕ) := (t >>> (32*k)) % radix

private lemma quotient [Fintype J] (p : J → ℕ) (h : card J < radix) (k : ℕ) :
    (∑ i, radix ^ p i) / radix ^ k =
      ∑ i, if k ≤ p i then radix ^ (p i - k) else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    let r (i : J) := if k+1 ≤ p i then 0 else radix ^ p i
    have e (i : J) : radix ^ p i =
        r i + radix ^ (k+1) * (if k+1 ≤ p i then radix ^ (p i - (k+1)) else 0) := by
      unfold r
      split
      · next h => rw [zero_add, ← pow_add, Nat.add_sub_of_le h]
      · simp
    have small : ∑ i, r i < radix ^ (k+1) := by
      calc
        _ ≤ ∑ _ : J, radix ^ k := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp [r]
          split
          · exact Nat.zero_le _
          · exact Nat.pow_le_pow_right (by decide) (by omega)
        _ = card J * radix ^ k := by simp
        _ < _ := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right h (by unfold radix; positivity)
    rw [Fintype.sum_congr _ _ e, Finset.sum_add_distrib, ← Finset.mul_sum,
      Nat.add_mul_div_left _ _ (by unfold radix; positivity), Nat.div_eq_of_lt small, zero_add]

/-- The digit read at k is exactly its multiplicity. -/
lemma digit [Fintype J] (p : J → ℕ) (h : card J < radix) (k : ℕ) :
    read (∑ i, radix ^ p i) k = hist p k := by
  have peel (i : J) :
      (if k ≤ p i then radix ^ (p i - k) else 0) =
        (if p i = k then 1 else 0) +
          radix * (if k+1 ≤ p i then radix ^ (p i - (k+1)) else 0) := by
    rcases lt_trichotomy (p i) k with hl|he|hg
    · simp [hl.not_ge, hl.ne, show ¬ k + 1 ≤ p i by omega]
    · simp [he]
    · simp only [ite_eq_left hg.le, ite_eq_right hg.ne', ite_eq_left (show k+1 ≤ p i from hg),
        zero_add, ← pow_succ']
      rw [show p i - (k+1) + 1 = p i - k by omega]
  unfold read
  rw [Nat.shiftRight_eq_div_pow, pow_mul, ← show radix = 2 ^ 32 from rfl, quotient p h,
    Fintype.sum_congr _ _ peel, Finset.sum_add_distrib, ← Finset.mul_sum,
    Nat.add_mul_mod_self_left]
  have he : (∑ i, if p i = k then 1 else 0) = hist p k := by
    simp [hist, card_subtype]
  have hk : hist p k < radix := by
    rw [← he, Finset.sum_boole]
    simpa using (Finset.card_filter_le Finset.univ (fun i => p i = k)).trans_lt
      (show (Finset.univ : Finset J).card < radix by simpa using h)
  rw [he, Nat.mod_eq_of_lt hk]

/-- List summation on the computation side of the certificate. -/
def sum (l : List R) (f : R → ℕ) := (l.map f).sum

lemma sum_eq (l : List R) (f : R → ℕ) : sum l f = ∑ i, f (l.get i) := by
  have h := congrArg (fun t : List R => (t.map f).sum) (List.ofFn_get l)
  rw [List.map_ofFn, List.sum_ofFn] at h
  exact h.symm

/-- Index a row of multiplicity n by n distinct positions. -/
abbrev Pos (l : List R) (w : R → ℕ) := Σ i : Fin l.length, Fin (w (l.get i))

def get (l : List R) (w : R → ℕ) (i : Pos l w) := l.get i.1

lemma sum_pos (l : List R) (w f : R → ℕ) :
    ∑ i : Pos l w, f (get l w i) = sum l (fun r => w r * f r) := by
  rw [Fintype.sum_sigma, sum_eq]
  simp [get]

lemma card_pos (l : List R) (w : R → ℕ) : card (Pos l w) = sum l w := by
  rw [card_sigma, sum_eq]
  simp

def packed (l : List R) (w f : R → ℕ) : ℕ :=
  sum l (fun r => w r <<< (32 * f r))

def bill (l : List R) (w f : R → ℕ) : ℕ :=
  let t := packed l w f
  sum l fun r => w r * Log.estimate (read t (f r))

/-- Sum of the approximated logarithms of the fiber sizes, counting
each position once. -/
noncomputable def charge [Fintype J] (p : J → T) := ∑ i, Log.estimate (hist p (p i))

lemma charge_bill (l : List R) (w : R → ℕ) (g : R → T) (e : T → ℕ)
    (inj : Function.Injective e) (small : sum l w < radix) :
    charge (g ∘ get l w) = bill l w (e ∘ g) := by
  let v := g ∘ get l w
  have pack : packed l w (e ∘ g) = ∑ i, radix ^ e (v i) := by
    refine Eq.trans ?_ (sum_pos l w (fun a => radix ^ e (g a))).symm
    simp only [packed, Nat.shiftLeft_eq, pow_mul, radix, Function.comp_apply]
  have val (i) : read (packed l w (e ∘ g)) (e (v i)) = hist v (v i) := by
    rw [pack]
    refine (digit (e ∘ v) (by rw [card_pos]; exact small) _).trans ?_
    unfold hist
    simp only [Function.comp_apply, inj.eq_iff]
  refine Eq.trans ?_ (sum_pos l w (fun a => Log.estimate (read (packed l w (e ∘ g)) (e (g a)))))
  exact Fintype.sum_congr _ _ fun i => congrArg Log.estimate (val i).symm

/-- For distinct rows the joint histogram is already in the input. -/
lemma charge_joint (l : List R) (w : R → ℕ) (g : R → T)
    (distinct : l.Pairwise (fun a b => g a ≠ g b)) :
    charge (g ∘ get l w) = sum l (fun r => w r * Log.estimate (w r)) := by
  have h (i j : Fin l.length) (he : g (l.get i) = g (l.get j)) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (List.pairwise_iff_get.mp distinct i j h he).elim
    · exact h
    · exact (List.pairwise_iff_get.mp distinct j i h he.symm).elim
  have eq (i : Pos l w) : hist (g ∘ get l w) ((g ∘ get l w) i) = w (get l w i) := by
    have he (j : Fin l.length) : g (l.get j) = g (l.get i.1) ↔ j = i.1 :=
      ⟨h j i.1, fun hj => congrArg (g ∘ l.get) hj⟩
    calc
      _ = ∑ j : Pos l w, if g (l.get j.1) = g (l.get i.1) then 1 else 0 := by
        unfold hist
        rw [card_subtype, Finset.sum_boole, Nat.cast_id]
        rfl
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp only [he, Finset.sum_const, Finset.card_univ, card_fin, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Fintype.sum_ite_eq', get]
  refine Eq.trans ?_ (sum_pos l w (fun r => Log.estimate (w r)))
  exact Fintype.sum_congr _ _ fun i => congrArg Log.estimate (eq i)

/-- Multiplying entropy by the common scale and adding the histogram charge
leaves an interval depending only on the number of positions. -/
lemma enclosure [Fintype J] [Fintype T] (p : J → T) :
    let n := card J
    Log.factor * entropy p + charge p ≤ (n : ℝ) * Log.estimate n + 2 * n ∧
      (n : ℝ) * Log.estimate n - 2 * n ≤ Log.factor * entropy p + charge p := by
  have h₁ : (∑ i, (Log.estimate (hist p (p i)) : ℝ)) ≤
      ∑ i, Log.factor * log (hist p (p i)) :=
    Finset.sum_le_sum fun i _ => (Log.bounds _).1
  have h₂ : (∑ i, Log.factor * log (hist p (p i))) ≤
      ∑ i, ((Log.estimate (hist p (p i)) : ℝ) + 2) :=
    Finset.sum_le_sum fun i _ => (Log.bounds _).2
  have e : (∑ i, Log.factor * log (hist p (p i))) =
      Log.factor * ∑ a, (hist p a : ℝ) * log (hist p a) := by
    rw [← Finset.mul_sum, ← Fintype.sum_fiberwise p (fun i => log (hist p (p i)))]
    congr 1
    apply Fintype.sum_congr
    intro a
    have h (i : {i // p i = a}) : p i.val = a := i.property
    simp [h, hist]
  rw [e] at h₁ h₂
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₂
  simp only [entropy, charge, Nat.cast_sum]
  have t := Nat.cast_nonneg (α := ℝ) (card J)
  have b := Log.bounds (card J)
  constructor <;> linarith only [h₁, h₂, mul_le_mul_of_nonneg_left b.1 t,
    mul_le_mul_of_nonneg_left b.2 t]

end Histogram
end F2Corners
