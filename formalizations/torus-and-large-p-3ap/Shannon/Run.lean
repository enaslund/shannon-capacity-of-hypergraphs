module

public import Shannon.Prefixes

@[expose] public section

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral Tests Filter

variable [regime : Policy] {V : Prices} {e : ℝ} (P : Probe V)

def linear (b : Bool) (s t : ℝ) := P.earn b (s-flip b t)

lemma linear_int (b s) : Mesh.LocalInt (P.linear b s) := fun _ _ =>
  ⟨P.integ b (by unfold flip; cases b <;> simp <;> fun_prop),
   P.integ b (by unfold flip; cases b <;> simp <;> fun_prop)⟩

lemma straight_payment (he : 0 < e) (hs : e ≤ 0.4) (b s) :
    (if b then (∫ t in (0:ℝ)..e, P.linear b s t) + (∫ t in (0:ℝ)..1-e, P.linear b s t)
     else (∫ t in (0:ℝ)..1, P.linear b s t)) ≤
       2*V.val (interval e)*(P.read straight he hs).earn b s := by
  apply le_trans _ (P.read_earn straight he hs b s)
  let f := P.charge straight e b s
  have hi : Mesh.LocalInt f := by
    intro a b'
    rw [intervalIntegrable_iff,uIoc]
    exact Integrable.of_bound (P.charge_meas _ _ _ _).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        unfold f charge; split
        · rw [Real.norm_of_nonneg (P.bounds _ _).1]; exact (P.bounds _ _).2
        simp)
  unfold f at hi
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← integral_of_le (by linarith : -e ≤ 1),
    ← integral_add_adjacent_intervals (hi (-e) 0) (hi _ _)]
  cases b
  · have h₁ : 0 ≤ ∫ t in -e..0, P.charge straight e false s t :=
      integral_nonneg (by linarith) fun t _ => by unfold charge; split; exact (P.bounds _ _).1; rfl
    apply le_add_of_nonneg_of_le h₁
    exact le_of_eq (integral_congr_Ioo_of_le zero_le_one (fun t ht => by
      simp [charge,linear,remain,straight,legal,flip,v,ht]))
  simp only [ite_true]
  rw [← integral_add_adjacent_intervals (hi 0 e) (hi _ 1)]
  have hn : 0 ≤ ∫ t in (0:ℝ)..e, P.charge straight e true s t :=
    integral_nonneg he.le fun t _ => by unfold charge; split; exact (P.bounds _ _).1; rfl
  apply add_le_add _ (le_add_of_nonneg_of_le hn _)
  · rw [integral_congr_Ioo_of_le (g := fun t => P.linear true s (0-t))
      (by linarith : -e ≤ 0) ?_, integral_comp_sub_left,sub_self,sub_neg_eq_add,zero_add]
    intro t ht
    simp only [charge,ite_eq_left (show legal e true t from .inl ht),remain,straight,v,ht.2,
      and_self,ite_true,id_eq,linear,flip]
    ring_nf
  rw [integral_congr_Ioo_of_le (g := fun t => P.linear true s (1-t))
    (by linarith : e ≤ 1) ?_, integral_comp_sub_left,sub_self]
  intro t ht
  simp [charge,ite_eq_left (show legal e true t from .inr ht),remain,straight,v,
    show ¬ t < 0 by linarith [ht.1],linear,flip]

variable {P} {S : Step ℝ}

def Step.use (S : Step ℝ) (h : S.Good) (P : Probe V) (he : 0 < e) (hs : e ≤ 0.4) :=
  let T := P.transform 0 (1/S.a) (one_div_pos.mpr h.2)
  ((T.read straight he hs).transform S.d S.b h.1).finish

lemma Step.lower {a : ℝ} {F : Jet ℝ} (h : S.Good) (hF : Jet.Valid F) (he : 0 < e)
    (hs : e ≤ 0.4) (i) (ha : 0 ≤ a)
    (hd : ∀ t, F 0 t ≤ a*P.earn i (flip i t)) (x : ℝ) (hx : x ∈ Ioo 0 (len i)) :
    S.sum e i F 0 x ≤ (a*(2*V.val (interval e)))*(S.use h P he hs).earn i (flip i x) := by
  let T := P.transform 0 (1/S.a) (one_div_pos.mpr h.2)
  let s := S.d+S.b*flip i x
  have aux (w) (hw : 0 ≤ w) :
      S.span i F w 0 x ≤ a*(∫ t in (0:ℝ)..w, T.linear i s t) := by
    rw [Step.window h hF,← intervalIntegral.integral_const_mul]
    apply integral_mono_on_of_le_Ioo hw (Step.window_int h hF _ _ _)
      ((T.linear_int _ _ _ _).const_mul _)
    intro t ht
    apply le_trans (hd _)
    unfold linear T
    rw [transform_earn]
    apply le_of_eq
    congr 2
    cases i <;> simp only [s,flip,start,Bool.false_eq_true,ite_false,ite_true]
    · ring
    have := h.2
    field_simp
    ring
  unfold use
  rw [finish_earn _ hx,transform_earn,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (T.straight_payment he hs i s) ha)
  unfold Step.sum
  split
  · rw [mul_add]
    exact add_le_add (aux e he.le) (aux _ (by linarith))
  exact aux _ zero_le_one

lemma run (V : Prices) (he : 0 < e) (hs : e ≤ 0.4)
    {L : List (Step ℝ)} (h : ∀ S ∈ L, S.Good) (a : ℝ) (ha : 0 ≤ a)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ a / (2*V.val (interval e))^n) :
    ∃ T : Probe V, ∀ i x, data e i L w 0 x ≤ a * T.earn i (flip i x) := by
  have hw₀ : w 0 ≤ a := by simpa using hw 0
  induction L generalizing w a with
  | nil =>
    refine ⟨terminal V, fun i x => ?_⟩
    simp only [data,Jet.above,Jet.anchor,Jet.flat,ite_true,pow_zero,mul_one,
      Nat.factorial_zero,Nat.cast_one,div_one]
    by_cases hx : (if i then (1:ℝ) else 0)<x
    · rw [ite_eq_left hx,terminal_earn V hx,mul_one]
      exact hw₀
    rw [ite_eq_right hx]
    exact mul_nonneg ha ((terminal V).bounds _ _).1
  | cons S L ih =>
    have hg := h S (by simp)
    have hL := fun t ht => h t (List.mem_cons_of_mem S ht)
    have hu : 0 < 2*V.val (interval e) := by linarith [V.interval_lower he.le]
    obtain ⟨T,ht⟩ := ih hL (a / (2*V.val (interval e))) (div_nonneg ha hu.le)
      (fun n => w (n+1)) (fun n => by
        simpa only [pow_succ',div_mul_eq_div_div] using hw (n+1)) (by simpa using hw 1)
    refine ⟨S.use hg T he hs,fun i x => ?_⟩
    rw [data,Jet.stop_zero _ _ _ _ (by cases i <;> norm_num [len])]
    split
    · rename_i hx
      have hh := Step.lower hg (valid e i hL _) he hs i (div_nonneg ha hu.le) (ht i) x hx
      rwa [div_mul_cancel₀ _ hu.ne'] at hh
    split
    · rename_i hx
      unfold Step.use
      rw [finish_full _ hx,mul_one]
      exact hw₀
    exact mul_nonneg ha ((S.use hg T he hs).bounds _ _).1

lemma weighted (V : Prices) (he : 0 < e) (hs : e ≤ 0.4)
    {L : List (Step ℝ)} (h : ∀ S ∈ L, S.Good)
    (a : ℝ) (ha : 0 ≤ a) (w : ℕ → ℝ) (hw : ∀ n, w n ≤ a / (2*V.val (interval e))^n) :
    ∃ T : Probe V, total e L w ≤ a * J 1 0 T.earn := by
  obtain ⟨T,hT⟩ := run V he hs h a ha w hw
  have hi (i) : data e i L w 1 (len i) - data e i L w 1 0 ≤
      ∫ x in (0:ℝ)..len i, a*T.earn i (flip i x) := by
    have hh := valid e i h w 0
    rw [← hh.2]
    refine integral_mono_on_of_le_Ioo (by cases i <;> norm_num [len]) (hh.1 _ _)
      ⟨(T.integ i (by unfold flip; split <;> fun_prop)).const_mul _,
       (T.integ i (by unfold flip; split <;> fun_prop)).const_mul _⟩
        (fun x _ => hT i x)
  refine ⟨T,?_⟩
  have hh := add_le_add (hi false) (hi true)
  simpa only [total,intervalIntegral.integral_const_mul,mul_add,flip,len,ite_true,
    ite_false,Bool.false_eq_true,integral_comp_sub_left,
    sub_self,sub_zero,J,one_mul,add_zero] using hh

end
end Shannon.Probe
