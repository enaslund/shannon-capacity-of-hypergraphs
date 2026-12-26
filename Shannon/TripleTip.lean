module

public import Shannon.ProductTree
public import Shannon.CapPrice

@[expose] public section

/-!
# The three-position auxiliary product in the December 25 capset search

All 18 leaves and the postorder choices are specified below.
The four profile labels are resolved to their physical frequencies on the
4,664-point grid. The theorem checks all readings in the actual product
and pays each of the three auxiliary prices exactly once.
-/
namespace Shannon.TripleTip
open Tensor (Graph Global)
open Target Ledger ProductTree
open scoped NNReal

def tree : Tree :=
  .node true 995119230769
    (.node true 796774488304
      (.node true 324968567251
        (.node false 215484296689
          (.node true 812836257310
            (.node true 995872003846 (.leaf 18) (.leaf 19))
            (.node true 995872003846 (.leaf 22) (.leaf 23)))
          (.node true 995872003846 (.leaf 0) (.leaf 1)))
        (.node false 330636373915
          (.node true 995872003846 (.leaf 2) (.leaf 3))
          (.node true 812836257310 (.leaf 8) (.leaf 12))))
      (.node false 417040669729
        (.node true 995872003846 (.leaf 4) (.leaf 5))
        (.node true 812836257310 (.leaf 10) (.leaf 14))))
    (.node false 407154168731
      (.node true 812836257310 (.leaf 9) (.leaf 13))
      (.node true 995872003846 (.leaf 6) (.leaf 7)))

def role (i : ℕ) : Fin 3 := ⟨i/8%3,Nat.mod_lt _ (by decide)⟩
def bit (m i : ℕ) : Fin 2 := ⟨i/m%2,Nat.mod_lt _ (by decide)⟩

def relation (i j k : ℕ) : Prop :=
  ((C3 (role i) (role j) (role k) ∧ S2 (bit 4 i) (bit 4 j) (bit 4 k)) ∧
    S2 (bit 2 i) (bit 2 j) (bit 2 k)) ∧ S2 (bit 1 i) (bit 1 j) (bit 1 k)

instance (i j k : ℕ) : Decidable (relation i j k) := by
  unfold relation C3 S2
  infer_instance

def reads (i j k : ℕ) := decide (relation i j k)

set_option maxHeartbeats 4000000 in
theorem legal : check reads tree = true := by decide +kernel

def uF := localFactor 812836257310
def vF := localFactor 646750730994
def wF := localFactor 995872003846

def pick (b : Fin 2) (f : Factor) : Expr := if b = 0 then f.ratio else []
def baseExpr (j : Fin 3) : Expr := if j = 2 then unit 0 else add (unit 0) (unit 0)
def input (i : ℕ) : Expr := add (add (add (baseExpr (role i)) (pick (bit 4 i) uF))
    (pick (bit 2 i) vF)) (pick (bit 1 i) wF)

def deduct (e : Expr) (f : Factor) := add e (scale (-1) f.cost)
def output := gate 997409615385 (deduct (deduct (deduct (expr input tree) wF) vF) uF) []

noncomputable section
variable {V : Global cap} {h x : ℝ → ℝ} {φ : ℕ → ℝ}

def base := ternary.graph ![4,4,2] ⟨0, by norm_num⟩
def host (a b c : ℝ) := Signed.product
  (Signed.product (Signed.product base (Binary.sun a)) (Binary.sun b)) (Binary.sun c)

def letter (a b c : ℝ) (i : ℕ) : (host a b c).val.Letter :=
  (((role i,bit 4 i),bit 2 i),bit 1 i)

def region (a b c : ℝ) : Region.Host ℕ where
  H := relation
  w i := ((host a b c).val.mass (letter a b c i) : ℝ)

private theorem bit_ok {f : Factor} {a : ℝ} (F : Priced V φ f a) (j : Fin 2) :
    Est φ (pick j f) ((Binary.sun a).val.mass j : ℝ) := by
  fin_cases j
  · change Est φ f.ratio (a.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ F.1.1.le]
    exact F.1
  · change Est φ [] ((1 : ℝ≥0) : ℝ)
    simpa using Est.one φ

private theorem base_ok (G : Good V h x φ) (j : Fin 3) :
    Est φ (baseExpr j) (base.val.mass j : ℝ) := by
  have h₂ := CapPrice.two_ok G
  have h₄ := h₂.mul h₂
  norm_num at h₄
  change Est φ _ ((![4,4,2] j : ℝ).toNNReal : ℝ)
  fin_cases j <;> norm_num [baseExpr] <;> assumption

private theorem input_ok (G : Good V h x φ) {a b c : ℝ} (A : Priced V φ uF a)
    (B : Priced V φ vF b) (C : Priced V φ wF c) (i : ℕ) :
    Est φ (input i) ((region a b c).w i) := by
  change Est φ _ (((base.val.mass (role i) * (Binary.sun a).val.mass (bit 4 i) *
    (Binary.sun b).val.mass (bit 2 i) * (Binary.sun c).val.mass (bit 1 i)) : ℝ≥0) : ℝ)
  simp only [NNReal.coe_mul]
  exact (((base_ok G _).mul (bit_ok A _)).mul (bit_ok B _)).mul (bit_ok C _)

private lemma charge {r a : ℝ} {f : Factor} {e : Expr} (hr : 0 < r)
    (A : Priced V φ f a) (B : Est φ e (r * Binary.s V a)) :
    Est φ (deduct e f) r := by
  have hs := (Binary.bounds V).pos A.1.1.le
  have t := B.2
  rw [rightBound,Real.log_mul hr.ne' hs.ne',add_div] at t
  refine ⟨hr,?_⟩
  rw [deduct,value_add,value_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  change value φ e ≤ rightBound r + rightBound (Binary.s V a) at t
  linarith only [t,A.2]

/-- The paid logarithmic comparison, valid at any common minimizing profile. -/
theorem sound (G : Good V h x φ) : Est φ output (S V (K V 4 4 2) 1) := by
  obtain ⟨a,A⟩ := localFactor_ok G 812836257310
  obtain ⟨b,B⟩ := localFactor_ok G 646750730994
  obtain ⟨c,C⟩ := localFactor_ok G 995872003846
  have p := support G (region a b c) (input_ok G A B C)
    (fun i j k r => decide_eq_true (show relation i j k from r)) tree legal (host a b c) (letter a b c)
    (fun _ _ _ t => t) (fun _ => rfl)
  have price : V.val (host a b c) = K V 4 4 2 * Binary.s V a * Binary.s V b * Binary.s V c := by
    unfold host
    rw [V.multiply _ _ _ rfl, V.multiply _ _ _ rfl, V.multiply _ _ _ rfl]
    rw [Target.K,ternary.eq V ⟨0,by norm_num⟩]
    rfl
  rw [price] at p
  have hk : 0 < K V 4 4 2 := (by norm_num : (0:ℝ) < 4).trans_le (ternary.lower V ![4,4,2] 0)
  have ha := (Binary.bounds V).pos A.1.1.le
  have hb := (Binary.bounds V).pos B.1.1.le
  exact Rank.gate_est G _ (charge hk A (charge (mul_pos hk ha) B
    (charge (mul_pos (mul_pos hk ha) hb) C p))) (Est.one _)

end
end Shannon.TripleTip
