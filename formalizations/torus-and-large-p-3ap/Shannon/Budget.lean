module

public import Shannon.Branches

@[expose] public section

namespace Shannon
noncomputable section
open MeasureTheory Set Filter Topology Alphabet
namespace Budget

variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [CompactSpace Y]
  (T : Budget X) (U : Budget Y)

/-- Keep only cylinders guaranteed to belong to the requested set. -/
def inner (E : Set X) (n : ℕ) : Set (T.block n) :=
  {u | ∀ x, T.proj n x = u → x ∈ E}

omit [CompactSpace X] in
lemma inner_mem {n : ℕ} {x : X} {E : Set X} (h : T.proj n x ∈ T.inner E n) : x ∈ E :=
  h _ rfl

lemma inner_open {E : Set X} (he : IsOpen E) (n) : IsOpen (T.inner E n) := by
  convert ((T.cont n).isClosedMap _ he.isClosed_compl).isOpen_compl using 1
  ext x
  simp [inner,imp_iff_not_or,or_comm]

omit [AddCommGroup Y] [CompactSpace Y] in
lemma tubes {E : Set (Y × X)} (he : IsOpen E) (n) :
    IsOpen {p : Y × T.block n | p.2 ∈ T.inner (Prod.mk p.1 ⁻¹' E) n} := by
  let D := {p : (Y × T.block n) × X | T.proj n p.2 = p.1.2 ∧ (p.1.1,p.2) ∉ E}
  have hd : IsClosed D :=
    (isClosed_eq ((T.cont n).comp continuous_snd) continuous_fst.snd).inter
      (he.isClosed_compl.preimage (continuous_fst.fst.prodMk continuous_snd))
  convert (isClosedMap_fst_of_compactSpace _ hd).isOpen_compl using 1
  ext ⟨x,y⟩
  simp [D,inner]

variable [regime : Policy] (V : Prices)

def step (E : Set X) (n : ℕ) := V.share (T.block n) (T.inner E n)

def gain (E : Set X) := ⨆ n, T.step V E n

lemma step_range {E : Set X} (he : IsOpen E) (n : ℕ) : T.step V E n ∈ Icc (0:ℝ) 1 :=
  ⟨V.share_pos _ _,V.share_one (T.inner_open he n).measurableSet⟩

lemma grows_step {E : Set X} (he : IsOpen E) : Monotone (T.step V E) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨C,f,hf,hp,hv⟩ := T.grows n
  have hsub : f ⁻¹' (T.inner E n ×ˢ (univ : Set C)) ⊆ T.inner E (n+1) := by
    rintro z h x rfl
    exact h.1 x (hp x).symm
  have hk := (T.inner_open he n).measurableSet
  have hl := (T.inner_open he (n+1)).measurableSet
  have hm := V.pay_move (C := T.block n ⊠ᵇ C) hl (hk.prod MeasurableSet.univ) hf hsub
  rw [V.pay_prod hk MeasurableSet.univ,← C.whole,V.pay_full] at hm
  unfold step Prices.share
  rw [hv,← mul_div_mul_right _ _ (C.pos V).ne']
  exact div_le_div_of_nonneg_right hm (mul_pos ((T.block n).pos V) (C.pos V)).le

lemma limit {E : Set X} (he : IsOpen E) : Tendsto (T.step V E) atTop (𝓝 (T.gain V E)) :=
  tendsto_atTop_ciSup (T.grows_step V he)
    ⟨1,by rintro _ ⟨n,rfl⟩; exact (T.step_range V he n).2⟩

lemma bounds {E : Set X} (he : IsOpen E) : T.gain V E ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (T.limit V he) (Eventually.of_forall (T.step_range V he))

lemma mono {E F : Set X} (he : IsOpen E) (hf : IsOpen F) (h : E ⊆ F) :
    T.gain V E ≤ T.gain V F := by
  apply le_of_tendsto_of_tendsto (T.limit V he) (T.limit V hf)
  exact Eventually.of_forall fun n => V.share_mono (T.inner_open he n).measurableSet
    (T.inner_open hf n).measurableSet fun _ hx x e => h (hx x e)

omit [CompactSpace X] in
lemma free : T.gain V univ = 1 := by
  have h (n) : T.step V univ n = 1 := by
    rw [step,show T.inner univ n = univ from eq_univ_of_forall (fun _ _ _ => mem_univ _),
      V.share_all]
  simp [gain,h]

lemma prod {E : Set X} {F : Set Y} (he : IsOpen E) (hf : IsOpen F) :
    (T.pair U).gain V (E ×ˢ F) = T.gain V E * U.gain V F := by
  apply tendsto_nhds_unique ((T.pair U).limit V (he.prod hf))
  apply ((T.limit V he).mul (U.limit V hf)).congr'
  apply Eventually.of_forall
  intro n
  have e : (T.pair U).inner (E ×ˢ F) n = T.inner E n ×ˢ U.inner F n := by
    ext ⟨x,y⟩
    obtain ⟨a,rfl⟩ := T.onto n x
    obtain ⟨b,rfl⟩ := U.onto n y
    constructor
    · exact fun h => ⟨fun u hu => (h (u,b) (Prod.ext hu rfl)).1,
        fun v hv => (h (a,v) (Prod.ext rfl hv)).2⟩
    · rintro ⟨h,k⟩ ⟨u,v⟩ h'
      exact ⟨h u (congrArg Prod.fst h'),k v (congrArg Prod.snd h')⟩
  simp only [step,e]
  exact (V.share_prod (T.inner_open he _).measurableSet (U.inner_open hf _).measurableSet).symm

lemma prepend (C : Box) {E : Set C} {F : Set X} (he : IsOpen E) (hf : IsOpen F) :
    (add C T).gain V (E ×ˢ F) = V.share C E * T.gain V F := by
  apply tendsto_nhds_unique ((add C T).limit V (he.prod hf))
  apply ((T.limit V hf).const_mul _).congr'
  apply Eventually.of_forall
  intro n
  have e : (add C T).inner (E ×ˢ F) n = E ×ˢ T.inner F n := by
    ext ⟨x,y⟩
    obtain ⟨b,rfl⟩ := T.onto n y
    constructor
    · exact fun h => ⟨(h (x,b) rfl).1,fun v hv => (h (x,v) (Prod.ext rfl hv)).2⟩
    · rintro ⟨h,k⟩ ⟨u,v⟩ h'
      have hu : u = x := congrArg Prod.fst h'
      exact ⟨hu.symm ▸ h,k v (congrArg Prod.snd h')⟩
  simp only [step,e]
  exact (V.share_prod he.measurableSet (T.inner_open hf _).measurableSet).symm

end Budget
end
end Shannon
