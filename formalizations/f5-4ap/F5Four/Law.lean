module

public import F5Four.Recover
public import Mathlib.Algebra.BigOperators.Field

/-!
# A distribution on the tests

Each shift P of support at most three has weight proportional to a
function of its multiplicities times the product of the site weights.
Given the shift, choose rows independently. A block may use any of
its witnesses. We sum their probabilities before taking powers.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset Real
open scoped Classical

def supp (P : Tags) := univ.filter fun i => P i ≠ 0
def alphabet (P : Tags) := (supp P).image P

/-- Percent multiplier determined by the number and set of nonzero entries. -/
def mult (n : ℕ) (s : Finset F) : ℕ :=
  match n with
  | 0 | 1 => 100
  | 2 => if s.card = 1 then 94 else if ∑ j ∈ s, j = 0 then 44 else 64
  | 3 => if s.card = 1 then 95 else if s.card = 2 then 41 else 23
  | _ => 0

def rate (n : ℕ) (s : Finset F) : ℝ := mult n s / (100 : ℝ)

def shiftRate (P : Tags) : ℝ := rate (supp P).card (alphabet P)

def rhoN (j : F) : ℕ :=
  match j.val with
  | 0 => denom
  | 1 => 1008492686887
  | 2 => 250511807263
  | 3 => 397661464086
  | _ => 1054842113260

def rho (j : F) : ℝ := (rhoN j : ℝ) / denom

def idx (P : Tags) (i : Site) : F := scale i * P i

def weight (P : Tags) := shiftRate P * ∏ i, rho (idx P i)
def total := ∑ P, weight P

/-- Upper bound on the normalizing constant. -/
def budget : ℝ := 1.231001

lemma budget_pos : 0 < budget := by unfold budget; norm_num
lemma denom_pos : 0 < (denom : ℝ) := by norm_num [denom]
lemma rho_nn (j : F) : 0 ≤ rho j := by unfold rho; positivity
lemma rate_nn (n : ℕ) (s : Finset F) : 0 ≤ rate n s := by unfold rate; positivity
lemma shiftRate_nn (P : Tags) : 0 ≤ shiftRate P := rate_nn _ _
lemma weight_nn (P : Tags) : 0 ≤ weight P :=
  mul_nonneg (shiftRate_nn _) (prod_nonneg fun _ _ => rho_nn _)

lemma rho_zero : rho 0 = 1 := by
  rw [rho, show rhoN 0 = denom by rfl, div_self denom_pos.ne']

lemma total_pos : 0 < total := by
  have q : weight 0 = 1 := by
    simp [weight, idx, rho_zero, shiftRate, supp, rate, mult]
  exact lt_of_lt_of_le (show 0 < weight 0 by rw [q]; exact one_pos) (single_le_sum (f := weight)
    (fun i _ => weight_nn i) (mem_univ (0 : Tags)))

def many (n : ℕ) : Bool := decide (1 < n)

def eta (j : F) (u : Bool) (m : Mode) (v : Plane) : ℝ :=
  rho j * ((hits j u m v : ℝ) / denom)

lemma eta_nn (j : F) (u : Bool) (m : Mode) (v : Plane) : 0 ≤ eta j u m v :=
  mul_nonneg (rho_nn _) (by positivity)

lemma eta_zero (u : Bool) (v : Plane) : eta 0 u 0 v = 1 := by
  rw [eta, hits_zero, rho_zero, one_mul, div_self denom_pos.ne']

lemma eta_base (j : F) (u : Bool) (v : Plane) : eta j u 0 v = eta j false 0 v := by
  cases u
  · rfl
  rw [eta, eta, same_hits]

def planeAt (y : Y) (i : Site) := sim (scale i) (extendY y i)

abbrev RowNo (j : F) := Fin (rows j).length
abbrev Draw (P : Tags) := (i : Site) → RowNo (idx P i)
abbrev Label := (P : Tags) × Draw P

def rowProb {j : F} (u : Bool) (s : RowNo j) : ℝ :=
  (((rows j).get s).amount u : ℝ) / denom

lemma rowProb_nn {j : F} (u : Bool) (s : RowNo j) : 0 ≤ rowProb u s := by
  unfold rowProb; positivity

private lemma sumRows (j : F) (f : Row → ℕ) :
    (∑ s : RowNo j, f ((rows j).get s)) = ((rows j).map f).sum := by
  rw [← List.sum_ofFn]
  have h : List.ofFn (fun i => f ((rows j).get i)) = (rows j).map f := by
    rw [← List.ofFn_get (rows j)] -- remove the get/map combination
    simp
  rw [h]

private lemma rows_total (j : F) (u : Bool) : ∑ s : RowNo j, rowProb u s = 1 := by
  simp only [rowProb, ← sum_div, ← Nat.cast_sum, sumRows j (fun r => r.amount u),
    amounts, div_self denom_pos.ne']

private lemma rows_pass (j : F) (u : Bool) (m : Mode) (v : Plane) :
    ∑ s : RowNo j, (if ((rows j).get s).passes m v then rowProb u s else 0) =
      (hits j u m v : ℝ) / denom := by
  rw [hits, ← sumRows, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro s _
  split <;> simp_all [rowProb]

def prob (P : Tags) (s : Draw P) :=
  weight P * ∏ i, rowProb (many (supp P).card) (s i)

lemma prob_nn (P : Tags) (s : Draw P) : 0 ≤ prob P s :=
  mul_nonneg (weight_nn _) (prod_nonneg fun _ _ => rowProb_nn _ _)

def success (z : Block) (P : Tags) (s : Draw P) : Prop :=
  ∃ A : Marked z P, ∀ i, ((rows (idx P i)).get (s i)).passes (A.mode i) (planeAt z.y i)

def credit (z : Block) (P : Tags) :=
  ∑ s : Draw P, if success z P s then prob P s else 0

def mass (z : Block) := ∑ P, credit z P

lemma credit_nn (z : Block) (P : Tags) : 0 ≤ credit z P :=
  sum_nonneg fun _ _ => ite_nonneg (prob_nn _ _) le_rfl

lemma mass_nn (z : Block) : 0 ≤ mass z := sum_nonneg fun _ _ => credit_nn _ _

lemma Marked.credit {z : Block} {P : Tags} (A : Marked z P) :
    shiftRate P * ∏ i, eta (idx P i) (many (supp P).card) (A.mode i) (planeAt z.y i) ≤
      Four.credit z P := by
  simp only [eta, prod_mul_distrib, ← mul_assoc, ← rows_pass]
  rw [Fintype.prod_sum, mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases e : ∀ i, ((rows (idx P i)).get (s i)).passes (A.mode i) (planeAt z.y i)
  · simp only [e, ite_true, ite_eq_left (show success z P s from ⟨A, e⟩)]
    exact le_rfl
  push Not at e
  obtain ⟨i, g⟩ := e
  rw [show shiftRate P * ∏ i, rho (idx P i) = weight P by rfl,
    prod_eq_zero (mem_univ i) (ite_eq_right g), mul_zero]
  exact ite_nonneg (prob_nn _ _) le_rfl

def law : Tests Block Label where
  prob t := prob t.1 t.2 / total
  nn t := div_nonneg (prob_nn _ _) total_pos.le
  total := by
    rw [← sum_div, Fintype.sum_sigma]
    simp only [prob, ← mul_sum, ← Fintype.prod_sum, rows_total, prod_const_one, mul_one]
    exact div_self total_pos.ne'
  wt z t := (if success z t.1 t.2 then prob t.1 t.2 else 0) / total
  nonneg _ _ := div_nonneg (ite_nonneg (prob_nn _ _) le_rfl) total_pos.le
  le z t := div_le_div_of_nonneg_right (by split; exact le_rfl; exact prob_nn _ _) total_pos.le

lemma law_mass (z : Block) : law.mass z = mass z / total := by
  simp only [Tests.mass, law, ← sum_div, Fintype.sum_sigma, mass, credit]

private lemma success_pair {a c : Block}
    (h : ∃ t, 0 < law.wt a t ∧ 0 < law.wt c t) : Paired a c := by
  obtain ⟨⟨P, s⟩, x, y⟩ := h
  have f (z : Block) (q : 0 < law.wt z ⟨P, s⟩) : success z P s := by
    by_contra g
    simp [law, g] at q
  obtain ⟨A, hA⟩ := f a x
  obtain ⟨G, hG⟩ := f c y
  exact ⟨P, A, G, fun i => ⟨_, List.get_mem _ (s i), hA i, hG i⟩⟩

lemma law_valid : law.Valid Block.word Block.u Block.v :=
  fun _ _ _ _ h x y => recovery h (success_pair x) (success_pair y)

lemma price_bound (hp : 0 < price) (hz : total ≤ budget) :
    (4 / budget) ^ price * ∑ z, mass z ^ price ≤ 4 * theta54 ^ 37 := by
  have t := law_valid.le hp
  have k : size Bool ^ 2 = 4 := by norm_num [size]
  rw [k, Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one] at t
  calc
    _ = 4 ^ price * ∑ z, (mass z / budget) ^ price := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [← Real.mul_rpow (div_nonneg (by norm_num) budget_pos.le) (mass_nn _),
        ← Real.mul_rpow (by norm_num) (div_nonneg (mass_nn _) budget_pos.le),
        div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ 4 ^ price * ∑ z, law.mass z ^ price := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun z _ => ?_
      rw [law_mass]
      exact Real.rpow_le_rpow (div_nonneg (mass_nn _) budget_pos.le)
        (div_le_div_of_nonneg_left (mass_nn _) total_pos hz) hp.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq (by
      have : 0 < (4 : ℝ) ^ price := by positivity
      field_simp)

end Shannon.Four
