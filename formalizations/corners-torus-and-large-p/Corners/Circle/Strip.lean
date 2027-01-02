module

public import Corners.Grid

/-! # The two lifting conditions differ on a thin diagonal strip -/

@[expose] public section
noncomputable section
namespace Corners

def strip : Block 1 :=
  {z | rep (z.1 0) ∈ Set.Ioo 0 (3/4:ℝ) ∧ rep (z.2 0) ∈ Set.Ioo 0 (3/4:ℝ) ∧
    |rep (z.1 0)-rep (z.2 0)| < 1/8}

lemma strip_meas : MeasurableSet strip := by
  have a : Measurable (fun z : Torus 1 × Torus 1 => rep (z.1 0)) := by fun_prop
  have b : Measurable (fun z : Torus 1 × Torus 1 => rep (z.2 0)) := by fun_prop
  exact (measurableSet_Ioo.preimage a).inter ((measurableSet_Ioo.preimage b).inter
    (measurableSet_lt (continuous_abs.measurable.comp (a.sub b)) measurable_const))

lemma strip_steps : Steps 1 strip := by
  rintro x y t ⟨_,_,c⟩ ⟨_,_,a⟩ ⟨_,_,b⟩ i
  simp only [one_smul,Fin.fin_one_eq_zero i,Pi.add_apply]
  apply sub_eq_zero.mp
  apply short_zero
  · simp only [AddCircle.coe_sub,coe_rep]
    abel
  · rw [abs_lt] at a b c ⊢
    simp only [Pi.add_apply] at a b c
    constructor <;> linarith

/-- Local sum identities force the increments along the progression to
be constant. Agreement at the two endpoint sums makes that constant zero. -/
lemma flat {m : ℕ} (hm : 0 < m) (A B : ℕ → ℝ)
    (h : ∀ i, i < m → A (i+1) + B i = A i + B (i+1))
    (k : ∀ i, i+1 < m → A (i+2) + B i = A (i+1) + B (i+1))
    (e : A m + B m = A 0 + B 0) : A 1 = A 0 := by
  let u := A 1 - A 0
  have a (i : ℕ) (hi : i < m) : A (i+1)-A i = u := by
    induction i with
    | zero => rfl
    | succ i ih => linarith only [ih (by omega),k i hi,h i (by omega)]
  have b (i : ℕ) (hi : i ≤ m) : A i + B i = A 0 + B 0 + 2*i*u := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith only [ih (by omega),a i hi,h i hi]
  have l : 2*(m:ℝ)*u = 0 := by linarith [b m le_rfl]
  exact sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (by positivity))

theorem strip_no_sum : ¬ Sums strip := by
  rintro ⟨q,a,b,c,hq,ha,_,_,e⟩
  let m := q+9
  have hm : 8 < m := by omega
  have h' : 8 < (m:ℝ) := by exact_mod_cast hm
  let s : ℝ := 1/(2*m)
  have sp : 0 < s := by unfold s; positivity
  have sm : (m:ℝ)*s = 1/2 := by unfold s; field_simp
  have st : 2*s < 1/8 := by nlinarith
  let x (i : ℕ) : ℝ := 1/8 + i*s
  let P (i : ℕ) : Torus 1 := fun _ => (x i : UnitAddCircle)
  have hp (i : ℕ) (hi : i ≤ m) : x i ∈ Set.Ioo 0 (3/4:ℝ) ∧ rep (P i 0) = x i := by
    have h : (i:ℝ)*s ≤ 1/2 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) sp.le).trans_eq sm
    have k : 0 < x i := by unfold x; positivity
    have l : x i < 3/4 := by unfold x; linarith
    exact ⟨⟨k,l⟩,rep_coe ⟨k.le,by linarith⟩⟩
  let A (i : ℕ) := a (P i) 0
  let B (i : ℕ) := b (P i) 0
  have eq (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (l : i ≤ j+2) (u : j ≤ i+2) :
      A i + B j = c (P i + P j) 0 := by
    apply congrFun (e _ _ ?_)
    change rep (P i 0) ∈ _ ∧ rep (P j 0) ∈ _ ∧ |rep (P i 0)-rep (P j 0)| < _
    rw [(hp i hi).2,(hp j hj).2]
    refine ⟨(hp i hi).1,(hp j hj).1,abs_lt.mpr ?_⟩
    have l' : (i:ℝ) ≤ j+2 := by exact_mod_cast l
    have u' : (j:ℝ) ≤ i+2 := by exact_mod_cast u
    unfold x
    constructor <;> nlinarith
  have h : A 1 = A 0 := by
    apply flat (m := m) (by omega) A B
    · intro i hi
      rw [eq (i+1) i (by omega) (by omega) (by omega) (by omega),
          eq i (i+1) (by omega) (by omega) (by omega) (by omega),add_comm (P _)]
    · intro i hi
      have k : P (i+2) + P i = P (i+1) + P (i+1) := by
        funext j
        simp only [P,Pi.add_apply,← AddCircle.coe_add]
        congr 1
        unfold x
        push_cast; ring
      rw [eq (i+2) i (by omega) (by omega) (by omega) (by omega),
        eq (i+1) (i+1) (by omega) (by omega) (by omega) (by omega),k]
    · have k : P m + P m = P 0 + P 0 := by
        funext j
        simp only [P,Pi.add_apply,← AddCircle.coe_add]
        rw [show x m+x m = x 0+x 0+1 by simp [x,sm]; ring,AddCircle.coe_add,
          show ((1:ℝ):UnitAddCircle) = 0 from (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by simp⟩,add_zero]
      rw [eq m m le_rfl le_rfl (by omega) (by omega),
        eq 0 0 (by omega) (by omega) (by omega) (by omega),k]
  have z : ((q*s:ℝ) : UnitAddCircle) = 0 := by
    have hs : (s : UnitAddCircle) = P 1 0 - P 0 0 := by
      simp only [P,← AddCircle.coe_sub]
      congr 1
      simp [x]
    rw [← smul_eq_mul,Nat.cast_smul_eq_nsmul,AddCircle.coe_nsmul,hs,smul_sub,← ha.2.2,← ha.2.2]
    exact sub_eq_zero.mpr (congrArg (fun r : ℝ => (r : UnitAddCircle)) h)
  have l : (q:ℝ) < m := by exact_mod_cast show q < m by omega
  have u : 0 < (q:ℝ)*s := by positivity
  exact u.ne' (short_zero z (by rw [abs_of_pos u]; nlinarith))

end Corners
