module

public import Shannon.Spare.Tags

@[expose] public section

/-!
# Two endpoint payments

The strict endpoint has the original payment. The other endpoint
keeps the current discount on either kind of stop.
-/

namespace Shannon.Probe
open Set MeasureTheory Alphabet Jet
noncomputable section

section
variable {R : Type} [Field R] [LinearOrder R]

def spare : List (Step R) → (ℕ → R) → Jet R
  | [], w => flat (w 0)
  | S :: L, w => flat (w 0) + Jet.stop 2 0
      (S.span false (spare L (fun n => w (n+1))) 1 - flat (w 0))

def endpoint (e : R) (L : List (Step R)) (w : ℕ → R) (b : Bool) :=
  if b then spare L w else data e false L w

def extra (e : R) (L : List (Step R)) (w : ℕ → R) :=
  total e L w + (spare L w 1 2 - spare L w 1 0)/2

end

variable {S : Step ℝ} {L : List (Step ℝ)} (e : ℝ) (w : ℕ → ℝ)

lemma spare_valid (h : ∀ S ∈ L, S.Good) : Valid (spare L w) := by
  induction L generalizing w with
  | nil => exact .constant _
  | cons S L ih =>
    have hs := h S (by simp)
    have a := Step.span_valid hs (ih (fun n => w (n+1)) (fun t ht => h t (by simp [ht]))) 1 false
    exact (Valid.constant _).add ((a.sub (Valid.constant _)).stopped _ _)

lemma endpoint_valid (h : ∀ S ∈ L, S.Good) (b) : Valid (endpoint e L w b) := by
  cases b
  · exact valid e false h w
  exact spare_valid w h

lemma endpoint_nil (b x) :
    endpoint e [] w b 0 x = if b = true ∨ 0 < x then w 0 else 0 := by
  cases b <;> simp [endpoint,spare,data,above,anchor,flat]

lemma endpoint_cons (S : Step ℝ) (L) (b x) :
    endpoint e (S::L) w b 0 x =
      if x ∈ Ioo (0:ℝ) 2 then S.span false (endpoint e L (fun n => w (n+1)) b) 1 0 x
      else if b = true ∨ 2 < x then w 0 else 0 := by
  cases b
  · simp only [Bool.false_eq_true,false_or]
    exact stop_zero (S.span false (data e false L (fun n => w (n+1))) 1) (w 0) 2 x (by norm_num)
  simp only [endpoint,ite_true,spare,Pi.add_apply,stop_zero _ _ _ _ (by norm_num : (0:ℝ)<2),
    Pi.sub_apply,flat,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,true_or]
  split_ifs <;> ring

lemma span_continuous {F : Jet ℝ} (h : Valid F) (S : Step ℝ) :
    Continuous (S.span false F 1 0) := by
  have c : Continuous (F 1) := by
    have a := intervalIntegral.continuous_primitive (h 0).1 0
    simp only [(h 0).2] at a
    simpa using a.add_const (F 1 0)
  simp only [Step.span,shift,prim,pow_zero,div_one]
  fun_prop

lemma endpoint_regular (h : ∀ S ∈ L, S.Good) (b : Bool) :
    Measurable (endpoint e L w b 0) ∧ ∃ C, ∀ x, ‖endpoint e L w b 0 x‖ ≤ C := by
  cases L with
  | nil =>
    simp only [funext (endpoint_nil e w b)]
    cases b <;> simp only [Bool.false_eq_true,false_or,true_or,ite_true]
    · exact ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const,
        ‖w 0‖,fun x => by split <;> simp⟩
    exact ⟨measurable_const,‖w 0‖,fun x => le_rfl⟩
  | cons S L =>
    have hf := span_continuous (endpoint_valid e (fun n => w (n+1))
      (fun t ht => h t (List.mem_cons_of_mem _ ht)) b) S
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0:ℝ) 2) hf.continuousOn
    rw [funext (endpoint_cons e w S L b)]
    refine ⟨Measurable.ite measurableSet_Ioo hf.measurable (Measurable.ite ?_
      measurable_const measurable_const),max C ‖w 0‖,?_⟩
    · cases b
      · simp only [Bool.false_eq_true,false_or]
        exact measurableSet_Ioi
      simp
    intro x
    dsimp only
    split
    · rename_i hx
      exact le_max_of_le_left (hC x (Ioo_subset_Icc_self hx))
    apply le_max_of_le_right
    split <;> simp

namespace Tag

variable {A : Alphabet} (T : Tag A)

def integral (F : Bool → Jet ℝ) := ∫ x in T.U, F (T.free x) 0 (T.budget x)

lemma integrable (h : ∀ S ∈ L, S.Good) : Integrable
    (fun x => endpoint e L w (T.free x) 0 (T.budget x)) := by
  have a (b : Bool) : Integrable (fun x => endpoint e L w b 0 (T.budget x)) := by
    obtain ⟨hm,C,hC⟩ := endpoint_regular e w h b
    exact Integrable.of_bound (hm.comp T.hb).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ => hC _)
  classical
  convert Integrable.piecewise T.hf (a true).integrableOn (a false).integrableOn using 1
  ext x
  simp only [piecewise,mem_ofPred]
  cases T.free x <;> rfl

end Tag

end
end Shannon.Probe
