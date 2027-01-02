module

public import Shannon.Spare.Continue

@[expose] public section

/-!
# Joint price of a list of tests
-/

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet
variable [regime : Policy] {V : Prices} {e a : ℝ} {L : List (Step ℝ)}
  {w : ℕ → ℝ} {P : Probe V}

namespace Tag
variable {A : Alphabet} (T : Tag A)

lemma inactive {b c : ℝ} {F : Bool → Jet ℝ} (ha : 0 ≤ a) (hc : c ≤ a)
    (h : ∀ x ∈ T.U, F (T.free x) 0 (T.budget x) =
      if T.free x = true ∨ b < T.budget x then c else 0)
    (h' : ∀ x ∈ T.U, b < T.budget x → ∀ y ∈ P.base.support, (T.budget x,y) ∈ P.sets false) :
    T.integral F * V.val P.base ≤ a * T.bill P := by
  classical
  let R := {x | T.free x = true ∨ b < T.budget x}
  have hm : MeasurableSet R := T.hf.union (measurableSet_lt measurable_const T.hb)
  have H : T.integral F = volume.real (T.U ∩ R) * c := by
    unfold integral
    rw [setIntegral_congr_fun T.hm (g := R.indicator (fun _ => c)),
      setIntegral_indicator hm,setIntegral_const,smul_eq_mul]
    intro x hx
    simpa [R,indicator] using h x hx
  have ht := T.stopped P (T.hm.inter hm) inter_subset_left fun x hx =>
    ⟨hx.1.1,hx.2,hx.1.2.imp_right fun hh => h' _ hx.1.1 hh x.2 hx.2⟩
  rw [H,mul_right_comm,mul_comm _ c]
  exact le_trans (mul_le_mul_of_nonneg_right hc (mul_nonneg measureReal_nonneg P.pos.le))
    (mul_le_mul_of_nonneg_left ht ha)

lemma add (F : Bool → Jet ℝ) (E : Set ℝ) (h : MeasurableSet E) (ha : 0 ≤ a)
    (hi : Integrable (fun x => F (T.free x) 0 (T.budget x)))
    (hs : ∀ (B : Tag A), (∀ x ∈ B.U, B.budget x ∈ E) →
      B.integral F * V.val P.base ≤ a * B.bill P)
    (ht : ∀ (B : Tag A), (∀ x ∈ B.U, B.budget x ∉ E) →
      B.integral F * V.val P.base ≤ a * B.bill P) :
    T.integral F * V.val P.base ≤ a * T.bill P := by
  let R := T.budget ⁻¹' E
  have hh : MeasurableSet R := h.preimage T.hb
  have h₁ := hs (T.trim R hh) (fun _ t => t.2)
  have h₂ := ht (T.trim Rᶜ hh.compl) (fun _ t => t.2)
  have hj : T.integral F =
      (T.trim R hh).integral F + (T.trim Rᶜ hh.compl).integral F := by
    have he : T.U = T.U ∩ R ∪ T.U ∩ Rᶜ := by
      rw [← inter_union_distrib_left,union_compl_self,inter_univ]
    unfold integral
    rw [he,setIntegral_union (disjoint_left.mpr fun _ hx hy => hy.2 hx.2)
      (T.hm.inter hh.compl) hi.integrableOn hi.integrableOn]
    rfl
  rw [hj,add_mul]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (T.split P E h) ha

end Tag

def Covers (P : Probe V) (F : Bool → Jet ℝ) (a : ℝ) :=
  ∀ {A : Alphabet} (T : Tag A), T.integral F * V.val P.base ≤ a*T.bill P

lemma covers_step {S : Step ℝ} (hg : S.Good) (hL : ∀ S ∈ L, S.Good) (he : 0 < e) (hs : e ≤ 0.4)
    (ha : 0 ≤ a) (hw : w 0 ≤ a)
    (hP : P.Covers (endpoint e L (fun n => w (n+1))) (a/(2*V.val (interval e)))) :
    (S.use hg P he hs).Covers (endpoint e (S::L) w) a := by
  intro A T
  have hall : ∀ t ∈ S::L, t.Good := by simpa using And.intro hg hL
  refine T.add _ (Ioo 0 2) measurableSet_Ioo ha (T.integrable e w hall) ?_ ?_
  · intro B h
    have hu : 0 < 2*V.val (interval e) := by linarith [V.interval_lower he.le]
    have hi := mul_le_mul_of_nonneg_left (hP (B.step S e)) hu.le
    rw [← mul_assoc _ (a/_), mul_div_cancel₀ _ hu.ne'] at hi
    apply le_trans _ (mul_le_mul_of_nonneg_left (B.advance (P := P) hg he hs h) ha)
    apply le_trans _ hi
    rw [B.cost_step hg e hL w h]
    change _ * V.val (interval e ⊗ₐ P.base) ≤ _
    rw [V.prod]
    exact le_of_eq (by ring)
  intro B h
  apply B.inactive (b := 2) ha hw
  · intro x hx
    rw [endpoint_cons,ite_eq_right (h x hx)]
  intro x _ h y hy
  exact Or.inr ⟨show win false (0+5*B.budget x) from by simp [win]; linarith,hy⟩

theorem spare_run (V : Prices) (he : 0 < e) (hs : e ≤ 0.4)
    (h : ∀ S ∈ L, S.Good) (ha : 0 ≤ a) (w : ℕ → ℝ)
    (hw : ∀ n, w n ≤ a / (2*V.val (interval e))^n) :
    ∃ T : Probe V, T.Covers (endpoint e L w) a ∧
      ∀ x, data e true L w 0 x ≤ a * T.earn true (1-x) := by
  have hw₀ : w 0 ≤ a := by simpa using hw 0
  induction L generalizing w a with
  | nil =>
    refine ⟨terminal V,?_,fun x => ?_⟩
    · intro A B
      exact B.inactive ha hw₀ (b := 0) (fun _ _ => endpoint_nil e w _ _)
        (fun _ _ t _ hy => ⟨t,hy⟩)
    simp only [data,Jet.above,Jet.anchor,Jet.flat,ite_true,pow_zero,mul_one,
      Nat.factorial_zero,Nat.cast_one,div_one]
    split
    · rename_i hx
      change _ ≤ a*(terminal V).earn true (flip true x)
      rw [terminal_earn (i := true) V hx,mul_one]
      exact hw₀
    exact mul_nonneg ha ((terminal V).bounds _ _).1
  | cons S L ih =>
    have hg := h S (by simp)
    have hL := fun t ht => h t (List.mem_cons_of_mem S ht)
    have hu : 0 < 2*V.val (interval e) := by linarith [V.interval_lower he.le]
    obtain ⟨T,ht,hT⟩ := ih hL (div_nonneg ha hu.le)
      (fun n => w (n+1)) (fun n => by
        simpa only [pow_succ',div_mul_eq_div_div] using hw (n+1)) (by simpa using hw 1)
    refine ⟨S.use hg T he hs,covers_step hg hL he hs ha hw₀ ht,fun x => ?_⟩
    change _ ≤ a*(S.use hg T he hs).earn true (flip true x)
    rw [data,Jet.stop_zero _ _ _ _ (by norm_num [len])]
    split
    · rename_i hx
      have hh := Step.lower (P := T) hg (valid e true hL _) he hs true
        (div_nonneg ha hu.le) hT x hx
      rwa [div_mul_cancel₀ _ hu.ne'] at hh
    split
    · rename_i hx
      unfold Step.use
      rw [finish_full _ hx,mul_one]
      exact hw₀
    exact mul_nonneg ha ((S.use hg T he hs).bounds _ _).1

end
end Shannon.Probe
