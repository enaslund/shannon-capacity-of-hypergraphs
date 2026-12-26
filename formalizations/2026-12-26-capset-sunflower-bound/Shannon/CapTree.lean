module

public import Shannon.CapLedger
public import Shannon.Nested

@[expose] public section

/-!
# Signed schedules with a nested capset seed

Each schedule can use either marked weight as the denominator in the
special binary factor. Both schedules start with the same pair of arms.
-/
namespace Shannon.CapTree
open Tensor (Global)
open Ledger Target Schedule Target.Nested

def source : Seed where
  center := constQ (lg 12 1)
  left := unit 5
  right := unit 6

def initial (f : ℕ → Factor) (t : Factor) (p : Program) : Expr :=
  match charge source f t p with
  | none => []
  | some e => add e (scale (-7) (unit 1))

def tree (b : ProductInput) : Expr :=
  let f := fun j => capFactor (b.atPos j)
  let t := capFactor b.term
  if b.source 0 = 2 then initial f t b.prog
  else nRow f t (fun j => capFactor (b.source (j+1))) b.tape b.prog

theorem factor_ok (V : Global cap) {h x : ℝ → ℝ} (M : MinProfile (Binary.s V) h x)
    (i : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ t, Priced V (prices h x (rightBound (capacity C3)) (rightBound (u V))
      (rightBound m) (rightBound (S V (u V) m)) (rightBound (zP V)) (rightBound (zM V))) (capFactor i) t := by
  have hu : 0 < u V := lt_of_lt_of_le (by norm_num) (Target.ordinary_bounds V).1
  unfold capFactor
  split
  · refine ⟨u V / m, ⟨div_pos hu hm,?_⟩,?_⟩
    · simp only [value_add,value_scale,value_unit,prices,Rat.cast_neg,Rat.cast_one,neg_one_mul]
      rw [rightBound,rightBound,rightBound,Real.log_div hu.ne' hm.ne',sub_div,sub_eq_add_neg]
    · have hs := (Binary.bounds V).pos (div_pos hu hm).le
      simp only [value_add,value_scale,value_unit,prices,Rat.cast_neg,Rat.cast_one,neg_one_mul]
      rw [Target.ordered_value V _ _ hm,Binary.homogeneity V hu.le hm,Binary.section_one,
        rightBound,rightBound,rightBound,Real.log_mul hm.ne' hs.ne',add_div]
      linarith
  split
  · have ht := Target.two V
    rw [Target.ordered_value V _ _ zero_lt_one,Binary.section_one] at ht
    refine ⟨2,⟨by norm_num,?_⟩,?_⟩
    · change value _ (unit 0) ≤ _
      rw [value_unit,prices,rightBound,div_self (Real.log_pos (by norm_num)).ne']
    · change _ ≤ value _ (unit 1)
      rw [value_unit,prices]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log ((Binary.bounds V).pos (by norm_num)) ht) (Real.log_pos (by norm_num)).le
  exact localFactor_ok (good_prices M _ _ _ _ _ _) i


theorem tree_ok (V : Global cap) {h x : ℝ → ℝ} (M : MinProfile (Binary.s V) h x)
    {m : ℝ} (hm : 0 < m) (b : ProductInput) :
    value (prices h x (rightBound (capacity C3)) (rightBound (u V))
      (rightBound m) (rightBound (S V (u V) m)) (rightBound (zP V)) (rightBound (zM V)))
      (tree b) ≤ 0 := by
  let φ := prices h x (rightBound (capacity C3)) (rightBound (u V))
    (rightBound m) (rightBound (S V (u V) m)) (rightBound (zP V)) (rightBound (zM V))
  have G : Good V h x φ := good_prices M _ _ _ _ _ _
  have F (i : ℕ) := factor_ok V M i hm
  simp only [tree]
  split
  · unfold initial
    cases ok : charge source (fun j => capFactor (b.atPos j)) (capFactor b.term) b.prog with
    | none => simp [value]
    | some e =>
      choose v hv using fun j => F (b.atPos j)
      obtain ⟨w,hw⟩ := F b.term
      have h₀ : Est φ (constQ (lg 12 1)) 12 := by
        simpa only [Nat.cast_ofNat] using Est.num G.zero 12 (by decide)
      have plus : Est φ (unit 5) (zP V) :=
        ⟨by linarith [(zP_bounds V).1],by rw [value_unit]; exact le_rfl⟩
      have minus : Est φ (unit 6) (zM V) :=
        ⟨by linarith [(zM_bounds V).1],by rw [value_unit]; exact le_rfl⟩
      have R : Ready V φ (basic 12 (zP V) (zM V)) 0 v source :=
        readyBasic V v h₀ plus minus
      have h : value φ e ≤ rightBound (Target.A V 12 (zP V) (zM V)) :=
        charge_le G R hv hw ok
      have pos : 0 < Target.A V 12 (zP V) (zM V) :=
        h₀.1.trans_le (signed.lower V ![12,zP V,zM V] 0)
      have upper := h.trans (div_le_div_of_nonneg_right (Real.log_le_log pos (seven V))
        (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
      rw [Real.log_pow,Nat.cast_ofNat,mul_div_assoc] at upper
      change value φ (add e (scale (-7) (unit 1))) ≤ 0
      rw [value_add,value_scale,value_unit,Rat.cast_neg,Rat.cast_ofNat,neg_mul]
      exact sub_nonpos.mpr upper
  · exact nRow_le G (fun j => F _) (F _) (fun j => F _) _ _

end Shannon.CapTree
