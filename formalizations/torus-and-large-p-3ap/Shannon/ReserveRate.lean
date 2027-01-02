module

public import Shannon.PlaneCost

@[expose] public section

namespace Shannon.Row.Plane
open Set Finset Alphabet
noncomputable section

def base := reserve 0 (by norm_num)
def reinforced := reserve 0.064 (by norm_num)

namespace Ledger
variable (T : Ledger)

def plan := if T.n = 0 then base else reinforced

def origin (x : ℝ) := (if T.n = 0 then 1.396 else 1.255968) + 1.67929*x
def upper (x : ℝ) := (if T.n = 0 then 1.396 else 1.466016) + 1.67929*x
def floor (b : Bool) (x : ℝ) := if b then 0.1 else min 0.1 (T.upper x - 1.094)
def stage (x : ℝ) (i : ℕ) := T.origin x+0.000210048*i

def utility (p b : Bool) (x : ℝ) :=
  (∑ i ∈ range (T.n+1), (T.W i-T.W (i+1))*curve (bonus p) (T.stage x i)) +
    overlap b*curve (bonus p) 2.094

def bill (b : Bool) (l : ℝ) := (1+overlap b)*square 0 l/2

def param (i : ℕ) : ℝ := 0.003*i
def argument (i : ℕ) : ℝ := 0.6-0.3*param i

lemma shape_eq : T.plan.p = shape := by unfold plan; split <;> rfl
lemma low_eq (x b) : initial T.plan x b = T.floor b x := by
  rw [initial_eq T.shape_eq]
  unfold floor upper plan edge
  split_ifs <;> try rfl
  all_goals congr 1; unfold Shape.width Reserve.Y; norm_num [base,reinforced,reserve,shape]; ring

lemma stage_eq {i} (hi : i ≤ T.n) (x) :
    limit T.plan x (param i) = T.stage x i := by
  unfold plan stage origin
  split
  · rw [show i = 0 by omega]
    simp [param,limit,base,reserve,edge,Shape.width,Reserve.Y,shape]
    ring
  simp [param,limit,reinforced,reserve,edge,Shape.width,Reserve.Y,shape]
  ring

lemma left_ok {x} (hx : -0.5 ≤ x) : 0.1 ≤ limit T.plan x 0 := by
  have h := T.stage_eq (Nat.zero_le _) x
  rw [show param 0 = 0 by simp [param]] at h
  rw [h]
  unfold stage origin
  split <;> norm_num <;> linarith

variable {T : Ledger} {p b : Bool} {x l : ℝ}
  [regime : Policy] {V : Prices} {H : Family}

def Funded (V : Prices) (T : Ledger) (p b : Bool) (H : Family) :=
  ∀ x, -0.5 ≤ x → T.utility p b x - bill b (T.floor b x) ≤ factor p * testPrice V H b x

def Available (V : Prices) (p : Bool) :=
  (p → regime.split) ∧ V.val full ≤ target p

lemma Valid.funded (h : T.Valid) (nv : T.n = 0 ∨ T.n = 1000) (hv : Available V p)
    (hm : Monotone H)
    (ok : ∀ i ≤ T.n, i ≠ 0 → overlap b + T.W i ≤ testPrice V H b (argument i)) :
    Funded V T p b (T.plan.tests H) := by
  have S : Schedule V H T.n b param T.W := by
    refine ⟨fun i j hij => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by norm_num),
      by simp [param],nv.symm.imp_left (fun a => by norm_num [a,param]),
      by norm_num [W,h.first],by simp [W,h.last],?_,?_,ok⟩
    · intro i hi
      unfold W; gcongr; exact (h.row i hi).1
    intro i hi
    refine ⟨by unfold W; positivity,?_⟩
    have he := (h.row i hi).2.1
    unfold W
    rw [div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast he
  intro x hx
  have hb := S.bound hm T.shape_eq (by unfold plan; split <;> rfl)
    (by unfold plan; split <;> rfl) (s := bonus p)
    (by cases p <;> norm_num [bonus]) (fun hp => hv.1 (by cases p <;> norm_num [bonus] at *))
    (T.left_ok hx)
  apply le_trans _ (hb.trans (mul_le_mul_of_nonneg_right _ (test_pos V _ _ _)))
  · rw [expected,T.low_eq,utility]
    refine sub_le_sub ?_ (le_of_eq (by unfold bill square hinge; rw [sub_zero]))
    apply add_le_add _ (mul_le_mul_of_nonneg_left _ (by unfold overlap; split <;> norm_num))
    · apply sum_le_sum
      intro i hi
      have hn := Nat.le_of_lt_succ (mem_range.mp hi)
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (S.dec i hn))
      rw [T.stage_eq hn]; exact curve_le _ _
    simpa using curve_le (bonus p) 2.094
  have ha : 0 ≤ V.val full := (Box.letter.pos V).le
  unfold factor
  gcongr
  exact hv.2

omit regime in
lemma Valid.at_point (h : T.Valid) {u v z : ℕ}
    (hu : point u = T.origin x) (hl : max 0 (T.floor b x) ≤ point v)
    (hz : T.accept p b u v z = true) :
    factor p * point z ≤ T.utility p b x - bill b (T.floor b x) := by
  have eq (i : ℕ) : pos u i = T.stage x i := by
    rw [stage,← hu,pos,point]; ring
  have ht := h.paid hz
  simp only [mean,eq] at ht
  apply ht.trans
  apply sub_le_sub_left
  unfold bill square hinge
  rw [sub_zero]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hl _) (by
      unfold overlap; split <;> norm_num)) (by norm_num)

lemma Funded.at_point (F : Funded V T p b H) (h : T.Valid) {u v z : ℕ}
    (hx : -0.5 ≤ x) (hu : point u = T.origin x) (hl : max 0 (T.floor b x) ≤ point v)
    (hz : T.accept p b u v z = true) : point z ≤ testPrice V H b x :=
  le_of_mul_le_mul_left ((h.at_point hu hl hz).trans (F x hx)) (by linarith [factor_gt p])

end Ledger
end
end Shannon.Row.Plane
