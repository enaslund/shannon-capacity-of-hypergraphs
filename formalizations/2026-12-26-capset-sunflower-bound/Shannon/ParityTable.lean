module

public import Shannon.LinePrice
public import Shannon.ParityTransfer

@[expose] public section

/-!
# Pricing the sites and blocks of a parity construction

A site is specified by a contact or by the unweighted ternary line.
The absent letter has weight one, so the inverse cost of each position
is read off from the normalized contact. A block is specified by two
positive integers giving the ratio of its discount to its complement.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

inductive Factor where
  | bit (i : ℕ)
  | unit
  | trit (i : ℕ)

structure Table where
  sites : List Factor
  keep : ℕ
  lose : ℕ

variable (b : Book) (M : Market) (D : Table)

def Table.atSite (i : ℕ) := D.sites[i]?.getD Factor.unit

noncomputable def Factor.site : Factor → Parity.Site
  | .bit i => ⟨false,(M.t i).v,(M.t i).vp⟩
  | .unit => ⟨true,1,one_pos⟩
  | .trit i => ⟨true,(M.tr i).ordinary,(M.tr i).ordinary_pos⟩

noncomputable def board : Parity.Board := fun i => (D.atSite i).site M

def Factor.isTrit : Factor → Bool
  | .bit _ => false
  | _ => true

def Factor.weight : Factor → Price
  | .bit i => ratio b i
  | .unit => N 1
  | .trit i => TA b i * IB b i

def Factor.total (f : Factor) := if f.isTrit then N 2 * f.weight b else f.weight b

def Factor.discount : Factor → Price
  | .bit i => Y b i
  | .unit => Price.inverse (ref b) 3
  | .trit i => TB b i

lemma Factor.flag (f : Factor) : (f.site M).trit = f.isTrit := by cases f <;> rfl

lemma Factor.weight_ok (f : Factor) : M.Valid b (f.weight b) (f.site M).weight := by
  cases f with
  | bit i => exact M.vratio b i
  | unit => exact M.one b
  | trit i =>
    have h := (M.trA b i).mul (M.ib b i)
    rw [← div_eq_mul_inv] at h
    exact h

lemma Factor.total_ok (f : Factor) : M.Valid b (f.total b) (f.site M).total := by
  rw [Factor.total,Parity.Site.total,f.flag]
  split
  · exact (M.two b).mul (f.weight_ok b M)
  · exact f.weight_ok b M

lemma Factor.cost_ok (f : Factor) : M.Valid b (f.discount b) ((f.site M).fee M.V)⁻¹ := by
  cases f with
  | bit i =>
    change M.Valid b _ (S M.V (M.t i).v 1)⁻¹
    rw [Contact.value,one_div,inv_inv]
    exact M.y b i
  | unit =>
    have e : K M.V 1 1 1 = capacity C3 :=
      (ternary.eq M.V ⟨0,one_pos⟩).trans (exact_cap M.V)
    change M.Valid b _ (K M.V 1 1 1)⁻¹
    rw [e]
    exact M.gammaInv b
  | trit i =>
    change M.Valid b _ (K M.V (M.tr i).ordinary (M.tr i).ordinary 1)⁻¹
    rw [TritContact.bill,one_div,inv_inv]
    exact M.trB b i

/-- The bits identify the actual occurrences, even for repeated factors. -/
def decode (m n : ℕ) : Parity.Mask := (Finset.range n).filter (m.testBit ·)

abbrev sites (m : ℕ) := decode m 32

lemma mem {m i : ℕ} : i ∈ sites m ↔ i < 32 ∧ m.testBit i := by
  simp [sites,decode]

lemma small (m : ℕ) : ∀ i ∈ sites m, i < 32 := fun _ h => (mem.mp h).1

lemma append {i : ℕ} (hi : i < 32) (m : ℕ) :
    sites (m ||| 2^i) = insert i (sites m) := by
  ext j
  rw [mem,Finset.mem_insert,mem,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases e : i = j
  · subst j
    simp [hi]
  · simp [e,Ne.symm e]

lemma join (m n : ℕ) : sites (m ||| n) = sites m ∪ sites n := by
  ext i
  simp only [Finset.mem_union,mem,Nat.testBit_or,Bool.or_eq_true,and_or_left]

lemma separate {m n : ℕ} (h : m &&& n = 0) : Disjoint (sites m) (sites n) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have e := congrArg (fun r : ℕ => r.testBit i) h
  simp [(mem.mp hi).2,(mem.mp hj).2] at e

def discount (m : ℕ) : ℕ → Price
  | 0 => N 1
  | n+1 => if m.testBit n then (D.atSite n).discount b * discount m n else discount m n

lemma discount_ok (m n : ℕ) :
    M.Valid b (discount b D m n) (Parity.bill M.V (board M D) (decode m n))⁻¹ := by
  unfold Parity.bill decode
  induction n with
  | zero => simpa [discount] using M.one b
  | succ n ih =>
    rw [discount,Finset.range_add_one,Finset.filter_insert]
    split
    · rw [Finset.prod_insert (by simp),mul_inv]
      exact ((D.atSite n).cost_ok b M).mul ih
    · exact ih

def Table.u := D.keep+1
def Table.v := D.u+(D.lose+1)
def Table.price := Price.fixed D.u D.v

lemma Table.bounds : 0 < D.u ∧ D.u < D.v := by unfold Table.v Table.u; omega

noncomputable def Table.block : Parity.Block where
  q := (D.u:ℝ)/D.v
  pos := div_pos (by exact_mod_cast D.bounds.1)
    (by exact_mod_cast D.bounds.1.trans D.bounds.2)
  lt := (div_lt_one (by exact_mod_cast D.bounds.1.trans D.bounds.2 : (0:ℝ) < D.v)).mpr
    (by exact_mod_cast D.bounds.2)

lemma center_ok (n : ℕ) : M.Valid b (D.price ^ n) (D.block.q ^ n) :=
  (M.fixed b D.bounds.1 (D.bounds.1.trans D.bounds.2)).pow n

end Shannon.Axial.Masks
