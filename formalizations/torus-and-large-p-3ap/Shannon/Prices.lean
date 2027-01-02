module

public import Shannon.Average

@[expose] public section

/-!
# Products with arbitrary common factors

If an inequality holds with every extra factor, it holds for the
normalized values. In logarithmic coordinates this is a closed convex
condition. Taking a common fixed point makes the values multiplicative.
-/

namespace Shannon
noncomputable section
open MeasureTheory Alphabet Set Finset Real

variable [regime : Policy]

structure Prices where
  val : Alphabet → ℝ
  bounds : ∀ A, A.value ≤ val A ∧ val A ≤ A.vol
  prod : ∀ A B, val (A ⊗ₐ B) = val A * val B
  compare : ∀ {ι : Type} [Fintype ι] (A : Alphabet) (B : ι → Alphabet) (w : ι → ℝ),
    (∀ i, 0 ≤ w i) →
    (∀ X : Alphabet, ∑ i, w i * (B i ⊗ₐ X).value ≤ (A ⊗ₐ X).value) →
    ∑ i, w i * val (B i) ≤ val A

namespace Prices

abbrev Pos := {A : Alphabet // 0 < A.value}

lemma pos_prod {A B : Alphabet} (ha : 0 < A.value) (hb : 0 < B.value) :
    0 < (A ⊗ₐ B).value := (mul_pos ha hb).trans_le (lower_prod _ _)

lemma zero_left {A : Alphabet} (h : ¬ 0 < A.value) (B : Alphabet) :
    (A ⊗ₐ B).value = 0 := by
  have e : A.value = 0 := le_antisymm (not_lt.mp h) (nonneg _)
  rw [comm]
  exact le_antisymm (by simpa [e] using upper_prod B A) (nonneg _)

def join (A B : Pos) : Pos := ⟨A.val ⊗ₐ B.val,pos_prod A.property B.property⟩

abbrev Log := Pos → ℝ

def point (X : Pos) : Log := fun A => log (A.val ⊗ₐ X.val).value - log X.val.value

def shift (A : Pos) : Log →ₗ[ℝ] Log where
  toFun u B := u (join B A) - u A
  map_add' u v := by ext; simp; ring
  map_smul' c u := by ext; simp; ring

lemma continuous (A : Pos) : Continuous (shift A) :=
  continuous_pi fun B => (continuous_apply (join B A)).sub (continuous_apply A)

@[simp] lemma shift_point (A X : Pos) : shift A (point X) = point (join A X) := by
  ext B
  change point X (join B A) - point X A = _
  simp [point,join,assoc]

def K : Set Log := closure (convexHull ℝ (Set.range point))

lemma initial (X : Pos) : point X ∈ K := subset_closure (subset_convexHull _ _ ⟨X,rfl⟩)

lemma convex : Convex ℝ K := (convex_convexHull _ _).closure

lemma transfer {C : Set Log} (hc : IsClosed C) (hv : Convex ℝ C) (h : ∀ X, point X ∈ C) :
    K ⊆ C :=
  closure_minimal (convexHull_min (Set.range_subset_iff.mpr h) hv) hc

lemma box {v} (h : v ∈ K) (A : Pos) : v A ∈ Set.Icc (log A.val.value) (log A.val.vol) := by
  have p := A.property
  refine transfer (C := {u | u A ∈ Set.Icc (log A.val.value) (log A.val.vol)})
    (isClosed_Icc.preimage (continuous_apply A)) ?_ ?_ h
  · exact (convex_Icc _ _).linear_preimage (LinearMap.proj A)
  intro X
  change point X A ∈ Set.Icc _ _
  have q := X.property
  have r := p.trans_le A.val.value_le
  obtain ⟨hl,hu⟩ := And.intro (lower_prod A.val X.val) (upper_prod A.val X.val)
  have hl' := Real.log_le_log (mul_pos p q) hl
  have hu' := Real.log_le_log (pos_prod p q) hu
  rw [log_mul p.ne' q.ne'] at hl'
  rw [log_mul r.ne' q.ne'] at hu'
  unfold point
  constructor <;> linarith

lemma compact : IsCompact K :=
  (isCompact_pi_infinite (fun A : Pos => isCompact_Icc (a := log A.val.value)
    (b := log A.val.vol))).of_isClosed_subset isClosed_closure fun _ h => box h

lemma stable (A : Pos) : MapsTo (shift A) K K :=
  transfer (C := shift A ⁻¹' K) (isClosed_closure.preimage (continuous A))
    (convex.linear_preimage _) (by intro X; rw [Set.mem_preimage,shift_point]; exact initial _)

lemma commute (A B : Pos) (v : Log) (h : v ∈ K) :
    shift A (shift B v) = shift B (shift A v) := by
  refine transfer (C := {u | shift A (shift B u) = shift B (shift A u)})
    (isClosed_eq ((continuous A).comp (continuous B)) ((continuous B).comp (continuous A))) ?_ ?_ h
  · intro u hu w hw a b _ _ _
    change shift A (shift B u) = shift B (shift A u) at hu
    change shift A (shift B w) = shift B (shift A w) at hw
    change shift A (shift B _) = _
    simp only [map_add,map_smul,hu,hw]
  intro X
  change shift A (shift B (point X)) = _
  simp only [shift_point]
  ext G
  unfold point join
  rw [Alphabet.swap A.val B.val X.val]
  have e : (G.val ⊗ₐ A.val ⊗ₐ B.val ⊗ₐ X.val).value =
      (G.val ⊗ₐ B.val ⊗ₐ A.val ⊗ₐ X.val).value := by
    rw [Alphabet.comm,Alphabet.comm G.val]
    exact Alphabet.equiv (MeasurableEquiv.prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans ((MeasurableEquiv.prodCongr
        MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc))
      (MeasurableEquiv.refl _))
      ((((measurePreserving_prodAssoc _ _ _).symm _).trans
        ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).trans
        (measurePreserving_prodAssoc _ _ _))).prod (MeasurePreserving.id _))
      (fun _ _ => rfl) (fun x => and_congr and_left_comm Iff.rfl)
  rw [e]

def coordinate (A : Alphabet) : Log →ₗ[ℝ] ℝ :=
  if h : 0 < A.value then LinearMap.proj ⟨A,h⟩ else 0

def payment (u : Log) (A : Alphabet) : ℝ :=
  if 0 < A.value then exp (coordinate A u) else 0

lemma payment_pos (u : Log) (A : Pos) : payment u A.val = exp (u A) := by
  simp [payment,coordinate,A.property]

lemma paid (X : Pos) (A : Alphabet) :
    payment (point X) A = (A ⊗ₐ X.val).value / X.val.value := by
  by_cases h : 0 < A.value
  · rw [payment_pos _ ⟨A,h⟩, point, exp_sub, exp_log (pos_prod h X.property),exp_log X.property]
  simp [payment,h,zero_left h]

lemma pay_continuous (A : Alphabet) : Continuous (fun u => payment u A) := by
  by_cases h : 0 < A.value
  · simp [payment,coordinate,h]
    exact (continuous_apply _).rexp
  simp [payment,h,continuous_const]

lemma comparison {v} (h : v ∈ K) {ι : Type} [Fintype ι] (A : Alphabet)
    (B : ι → Alphabet) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (H : ∀ X : Alphabet, ∑ i, w i * (B i ⊗ₐ X).value ≤ (A ⊗ₐ X).value) :
    ∑ i, w i * payment v (B i) ≤ payment v A := by
  let C := {u : Log | ∑ i, w i * payment u (B i) ≤ payment u A}
  have eq (u : Log) : u ∈ C ↔
      (∑ i, w i * (payment u (B i) / exp (coordinate A u))) ≤
      (if 0 < A.value then 1 else 0) := by
    change (_ ≤ payment u A) ↔ _
    simp only [← mul_div_assoc,← Finset.sum_div]
    rw [div_le_iff₀ (exp_pos _)]
    simp [payment,ite_mul]
  refine transfer (C := C) (isClosed_le
    (continuous_finsetSum _ fun i _ => continuous_const.mul (pay_continuous (B i)))
    (pay_continuous A)) ?_ ?_ h
  · intro u hu v hv a b ha hb he
    rw [eq] at hu hv ⊢
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb) |>.trans (le_of_eq (by rw [← add_mul,he,one_mul])))
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm a,mul_left_comm b,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_cases hB : 0 < (B i).value
    · simp only [payment,ite_eq_left hB,← exp_sub,map_add,map_smul,smul_eq_mul]
      rw [add_sub_add_comm,← mul_sub,← mul_sub]
      exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb he
    simp [payment,hB]
  intro X
  change (_ ≤ payment (point X) A)
  simp only [paid,← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (H X.val) X.property.le

def ofFixed (v : Log) (h : v ∈ K) (hf : ∀ A, shift A v = v) : Prices where
  val := payment v
  compare := comparison h
  bounds A := by
    by_cases ha : 0 < A.value
    · rw [payment_pos _ ⟨A,ha⟩]
      obtain ⟨hl,hu⟩ := box h ⟨A,ha⟩
      constructor
      · exact (exp_log ha).symm.le.trans (exp_le_exp.mpr hl)
      exact (exp_le_exp.mpr hu).trans (exp_log (ha.trans_le A.value_le)).le
    simp [payment,ha,not_lt.mp ha,(A.nonneg.trans A.value_le)]
  prod A B := by
    by_cases ha : 0 < A.value
    · by_cases hb : 0 < B.value
      · let X : Pos := ⟨A,ha⟩
        let Y : Pos := ⟨B,hb⟩
        change payment v (join X Y).val = payment v X.val * payment v Y.val
        rw [payment_pos _ (join X Y),payment_pos _ X,payment_pos _ Y,← exp_add]
        exact congrArg exp (sub_eq_iff_eq_add.mp (congrFun (hf Y) X))
      simp [payment,hb,Alphabet.comm A B,zero_left hb]
    simp [payment,ha,zero_left ha]

lemma symmetry (A B : Pos) {v : Log} (hv : v ∈ K) : v (join A B) = v (join B A) := by
  refine transfer (C := {u | u (join A B) = u (join B A)})
    (isClosed_eq (continuous_apply _) (continuous_apply _)) ?_ ?_ hv
  · intro u hu w hw a b _ _ _
    change u _ = u _ at hu
    change w _ = w _ at hw
    simp only [mem_ofPred_eq,Pi.add_apply,Pi.smul_apply,hu,hw]
  intro X
  simp [point,join,assoc,Alphabet.swap A.val B.val]

lemma at_target (A : Pos) {b : ℝ} (hb : 0 < b) (W : ℕ → Pos)
    (hz : (W 0).val.value = 1) (hs : ∀ n, W (n+1) = join A (W n))
    (hw : ∀ n, 0 < n → (W n).val.value ≤ b^n) : ∃ V : Prices, V.val A.val ≤ b := by
  let v := fun n => point (W n)
  obtain ⟨u,hu,he,hu'⟩ := Average.fixed compact convex (shift A) (continuous A)
    v (fun n => initial _) (fun n => by simp [v,hs])
  have lo : u A ≤ log b := by
    refine hu' {f | f A ≤ log b} (isClosed_le (continuous_apply A) continuous_const) ?_
    intro n hn
    change Average.avg v n A ≤ _
    rw [Average.eval,div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
    have h (i : ℕ) : v i A = log (W (i+1)).val.value - log (W i).val.value := by
      rw [hs]; rfl
    simp_rw [h]
    rw [Finset.sum_range_sub (fun i => log (W i).val.value),hz,log_one,sub_zero,← log_pow]
    exact log_le_log (W n).property (hw n hn)
  let S := {f : Log | f ∈ K ∧ shift A f = f ∧ f A ≤ log b}
  have hc : IsCompact S := compact.inter_right ((isClosed_eq (continuous A) continuous_id).inter
    (isClosed_le (continuous_apply A) continuous_const))
  have hv : Convex ℝ S := by
    rintro f ⟨hf,hf',hf''⟩ g ⟨hg,hg',hg''⟩ a b ha hb he
    refine ⟨convex hf hg ha hb he,by rw [map_add,map_smul,map_smul,hf',hg'],?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hf'' ha)
      (mul_le_mul_of_nonneg_left hg'' hb)).trans (by rw [← add_mul,he,one_mul])
  have hi (B : Pos) : MapsTo (shift B) S S := by
    rintro f ⟨hf,hf',hf''⟩
    refine ⟨stable B hf,by rw [commute A B f hf,hf'],?_⟩
    have hh : f (join B A) - f A = f B := congrFun hf' B
    change f (join A B) - f B ≤ _
    rw [symmetry A B hf]
    linarith
  obtain ⟨f,hf,hF⟩ := Average.simultaneous hc hv ⟨u,hu,he,lo⟩ shift continuous hi
    (fun a b g hg => commute a b g hg.1)
  refine ⟨ofFixed _ hf.1 hF,?_⟩
  change payment f A.val ≤ b
  rw [payment_pos]
  exact (exp_le_exp.mpr hf.2.2).trans (exp_log hb).le

end Prices

namespace Alphabet

def unit := region (Set.univ : Set (Torus 0)) MeasurableSet.univ

lemma unit_value : unit.value = 1 := by
  have h : unit.Accepts 0 Set.univ := by
    refine ⟨MeasurableSet.univ,fun _ _ => Set.mem_univ _,0,.done ?_⟩
    exact fun _ _ _ _ => Subsingleton.elim (α := Torus 0) _ _
  exact le_antisymm (unit.value_le.trans_eq (by change volume.real (Set.univ : Set unit) = 1; simp)) (by simpa using h.le)

def power (A : Alphabet) : ℕ → Alphabet
  | 0 => unit
  | n+1 => A ⊗ₐ power A n

def cost (A : Alphabet) := sSup {r : ℝ | 0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ r^n ≤ (power A n).value}

lemma cost_le {A : Alphabet} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n, 0 < n → (A.power n).value ≤ b^n) : A.cost ≤ b := by
  unfold cost
  refine csSup_le ?_ ?_
  · exact ⟨0,le_rfl,1,one_pos,by rw [pow_one]; exact nonneg _⟩
  rintro r ⟨_,n,hn,hr⟩
  exact le_of_pow_le_pow_left₀ hn.ne' hb (hr.trans (h n hn))

end Alphabet

namespace Prices

lemma nonnegative (V : Prices) (A : Alphabet) : 0 ≤ V.val A :=
  (nonneg A).trans (V.bounds A).1

lemma unit_val (V : Prices) : V.val unit = 1 :=
  le_antisymm ((V.bounds unit).2.trans_eq (by change volume.real (Set.univ : Set unit) = 1; simp))
    (unit_value.symm.le.trans (V.bounds unit).1)

lemma power_val (V : Prices) (A : Alphabet) (n : ℕ) : V.val (A.power n) = V.val A ^ n := by
  induction n with
  | zero => rw [Alphabet.power,V.unit_val,pow_zero]
  | succ n ih => rw [Alphabet.power,V.prod,ih,pow_succ']

lemma cost_bound (V : Prices) (A : Alphabet) : A.cost ≤ V.val A :=
  cost_le (V.nonnegative _) fun n _ => (V.bounds _).1.trans_eq (V.power_val A n)

theorem exists_prices : Nonempty Prices := by
  obtain ⟨u,h,f⟩ := Average.simultaneous compact convex
    ⟨_,initial ⟨unit,by rw [unit_value]; exact one_pos⟩⟩ shift continuous stable commute
  exact ⟨ofFixed u h f⟩

theorem exists_at (A : Alphabet) : ∃ V : Prices, V.val A = A.cost := by
  obtain ⟨U⟩ := exists_prices
  have h (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (hn : 0 < n) (hl : r^n ≤ (A.power n).value) : r ≤ A.cost :=
    le_csSup ⟨U.val A,by
      rintro a ⟨_,i,hi,ha⟩
      apply le_of_pow_le_pow_left₀ hi.ne' (U.nonnegative A)
      exact ha.trans ((U.bounds _).1.trans_eq (U.power_val A i))⟩ ⟨hr,n,hn,hl⟩
  have low : A.value ≤ A.cost := by
    apply h _ A.nonneg 1 one_pos
    simpa [Alphabet.power,unit_value] using lower_prod A unit
  by_cases ha : 0 < A.value
  · have hp (n : ℕ) : 0 < (A.power n).value := by
      induction n with
      | zero => rw [Alphabet.power,unit_value]; exact one_pos
      | succ n ih => exact pos_prod ha ih
    let W : ℕ → Pos := fun n => ⟨A.power n,hp n⟩
    obtain ⟨V,hv⟩ := at_target ⟨A,ha⟩ (ha.trans_le low) W unit_value
      (fun _ => rfl) (by
        intro n hn
        let r := (A.power n).value ^ (n:ℝ)⁻¹
        have hr : r^n = (A.power n).value := Real.rpow_inv_natCast_pow (hp n).le hn.ne'
        exact hr.symm.le.trans (pow_le_pow_left₀ (Real.rpow_nonneg (hp n).le _)
          (h r (Real.rpow_nonneg (hp n).le _) n hn hr.le) n))
    exact ⟨V,hv.antisymm (V.cost_bound A)⟩
  obtain ⟨u,hu,hf⟩ := Average.simultaneous compact convex
    ⟨_,initial ⟨unit,by rw [unit_value]; exact one_pos⟩⟩ shift continuous stable commute
  refine ⟨ofFixed u hu hf, le_antisymm ?_ (cost_bound _ _)⟩
  change payment u A ≤ _
  exact (show payment u A = 0 from by simp [payment,ha]).le.trans
    (A.nonneg.trans low)

end Prices
end
end Shannon
