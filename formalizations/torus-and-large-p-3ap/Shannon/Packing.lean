module

public import Shannon.Staged

@[expose] public section

/-!
# Powers and open conclusions

We slice in reverse order. After the later readings are handled on
a compact block, a small enough defect in the current reading suffices
on that block. A single thin layer over many such blocks enforces that
condition on every one, with arbitrarily small loss in exponential rate.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Finset

namespace Packing

variable {X : Type} [TopologicalSpace X]
  {R S : Weak X} {E : Set X} {r : ℝ}

def region (R : Weak X) := {p : X × X × X | R p.1 p.2.1 p.2.2}

def every (n : ℕ) (R : Weak X) : Weak (Fin n → X) :=
  fun x y z => ∀ i, R (x i) (y i) (z i)

def closeOn (R : Weak X) (E : Set X) :=
  IsClosed ((E ×ˢ E ×ˢ E) ∩ region R)

lemma closeOn.mono (hr : closeOn R E) {F} (hf : IsClosed F) (hs : F ⊆ E) : closeOn R F := by
  have h := (hf.prod (hf.prod hf)).inter hr
  have e : (F ×ˢ F ×ˢ F) ⊆ E ×ˢ E ×ˢ E := prod_mono hs (prod_mono hs hs)
  rwa [← inter_assoc,inter_eq_self_of_subset_left e] at h

lemma closeOn.power {n : ℕ} {K : Set (Fin n → X)} (hr : closeOn R E)
    (hk : IsClosed K) (hs : ∀ x ∈ K, ∀ i, x i ∈ E) : closeOn (every n R) K := by
  let a (i : Fin n) (p : (Fin n → X) × (Fin n → X) × (Fin n → X)) :=
    (p.1 i,p.2.1 i,p.2.2 i)
  have he : (K ×ˢ K ×ˢ K) ∩ region (every n R) =
      (K ×ˢ K ×ˢ K) ∩ ⋂ i, a i ⁻¹' ((E ×ˢ E ×ˢ E) ∩ region R) := by
    ext p
    simp only [mem_inter_iff,mem_iInter,Set.mem_preimage]
    refine and_congr_right fun hp => ⟨fun h i => ⟨?_,h i⟩,fun h i => (h i).2⟩
    exact ⟨hs _ hp.1 i,hs _ hp.2.1 i,hs _ hp.2.2 i⟩
  unfold closeOn
  rw [he]
  exact (hk.prod (hk.prod hk)).inter (isClosed_iInter fun _ => hr.preimage (by unfold a; fun_prop))

lemma open_every (n : ℕ) (h : IsOpen (region S)) : IsOpen (region (every n S)) := by
  let a (i : Fin n) (p : (Fin n → X) × (Fin n → X) × (Fin n → X)) :=
    (p.1 i,p.2.1 i,p.2.2 i)
  rw [show region (every n S) = ⋂ i, a i ⁻¹' region S by ext; simp [a,region,every]]
  exact isOpen_iInter_of_finite fun _ => h.preimage (by unfold a; fun_prop)

variable [CompactSpace X]

lemma gap {f : X → ℝ} (hr : closeOn R E) (hs : IsOpen (region S))
    (hf : ContinuousOn f E)
    (h : ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, R x y z → f x+f z ≤ 2*f y → S x y z) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E,
      R x y z → f x+f z - 2*f y < c → S x y z := by
  let A := ((E ×ˢ E ×ˢ E) ∩ region R) ∩ (region S)ᶜ
  have ha : IsCompact A := (hr.inter hs.isClosed_compl).isCompact
  let g (p : X × X × X) := f p.1 + f p.2.2 - 2*f p.2.1
  have hg : ContinuousOn g A :=
    ((hf.comp continuous_fst.continuousOn (fun _ ha => ha.1.1.1)).add
      (hf.comp (continuous_snd.snd.continuousOn) (fun _ ha => ha.1.1.2.2))).sub
        (continuousOn_const.mul (hf.comp continuous_snd.fst.continuousOn
          (fun _ ha => ha.1.1.2.1)))
  rcases A.eq_empty_or_nonempty with he|hne
  · refine ⟨1,one_pos,fun x hx y hy z hz e _ => by_contra fun hm => ?_⟩
    exact Set.notMem_empty _ (he ▸ (show (x,y,z) ∈ A from ⟨⟨⟨hx,hy,hz⟩,e⟩,hm⟩))
  obtain ⟨p,hp,hm⟩ := ha.exists_isMinOn hne hg
  refine ⟨g p,?_,fun x hx y hy z hz e he => by_contra fun hn =>
    he.not_ge (hm (show (x,y,z) ∈ A from ⟨⟨⟨hx,hy,hz⟩,e⟩,hn⟩))⟩
  exact sub_pos.mpr <| lt_of_not_ge fun hl =>
    hp.2 (h _ hp.1.1.1 _ hp.1.1.2.1 _ hp.1.1.2.2 hp.1.2 hl)

variable [MeasureSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure (volume : Measure X)] [AddCommGroup X] [IsTopologicalAddGroup X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]

local instance prob (n : ℕ) : IsProbabilityMeasure (volume : Measure (Fin n → X)) where
  measure_univ := by rw [volume_pi,Measure.pi_univ]; simp

local instance haar (n : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Fin n → X)) :=
  Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin n => X)

def group (k n : ℕ) : (Fin (k*n) → X) →+ (Fin k → Fin n → X) where
  toFun x i j := x (finProdFinEquiv (i,j))
  map_zero' := rfl
  map_add' _ _ := rfl

lemma preserves (k n : ℕ) : MeasurePreserving (group (X := X) k n) := by
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun x : Fin (k*n) → X => fun i j => x (finProdFinEquiv (i,j)))
    fun_prop
  · intro x
    refine ⟨fun i => Function.uncurry x (finProdFinEquiv.symm i),?_⟩
    funext i j
    change Function.uncurry x (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · simp

def Packed (E : Set X) (R S : Weak X) (r : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ K : Set (Fin n → X), MeasurableSet K ∧
    (∀ x ∈ K, ∀ i, x i ∈ E) ∧ r^n < volume.real K ∧
    ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, every n R x y z → every n S x y z

lemma stack {n : ℕ} (hn : 0 < n) {K : Set (Fin n → X)}
    (hm : MeasurableSet K) (hs : ∀ x ∈ K, ∀ i, x i ∈ E) (hr : 0 < r)
    (hv : r^n < volume.real K)
    {f : (Fin n → X) → ℝ} (hf : Measurable f) {B c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ K, f x ∈ Set.Icc 0 B)
    (hl : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, every n R x y z → 2*f y ≤ f x+f z)
    (he : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, every n R x y z →
      f x+f z-2*f y < c → every n S x y z) (hB : 0 ≤ B) :
    Packed E R S r := by
  obtain ⟨L,hL⟩ := exists_nat_gt (B/(c/2))
  by_contra h
  apply hv.not_ge
  apply DirectedOrder.remove_linear (pow_pos hr n) L
  intro k hk
  let g (x : Fin (k*n) → X) := ∑ i, f (group k n x i)
  let T := group k n ⁻¹' (Set.univ.pi fun _ => K)
  have h₀ := preserves (X := X) k n
  have hT : MeasurableSet T := (MeasurableSet.univ_pi fun _ => hm).preimage h₀.measurable
  have hvT : volume.real T = volume.real K ^ k := by
    unfold T
    rw [h₀.measureReal_preimage (MeasurableSet.univ_pi fun _ => hm).nullMeasurableSet,pi_volume]
  have hK (x) (hx : x ∈ T) (i) : group k n x i ∈ K := hx _ (Set.mem_univ i)
  have hg : Measurable g := by
    have := h₀.measurable
    unfold g
    fun_prop
  have hb' (x) (hx : x ∈ T) : g x ∈ Set.Icc 0 ((k:ℝ)*B) := by
    refine ⟨sum_nonneg fun i _ => (hb _ (hK _ hx i)).1,?_⟩
    simpa using sum_le_sum (s := Finset.univ) (g := fun _ => B)
      (fun i _ => (hb _ (hK _ hx i)).2)
  obtain ⟨A,hA,hA',ha,hg'⟩ := slab hT hg (by positivity) (half_pos hc) hb'
  have H : volume.real A ≤ r^(k*n) := by
    by_contra! hn'
    apply h
    refine ⟨k*n,Nat.mul_pos hk hn,A,hA',?_,hn',?_⟩
    · intro x hx j
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective j
      exact hs _ (hK x (hA hx) i) j
    intro x hx y hy z hz e j
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective j
    have ee (l) : every n R (group k n x l) (group k n y l) (group k n z l) :=
      fun t => e (finProdFinEquiv (l,t))
    have hi : ∀ l ∈ Finset.univ, 0 ≤ f (group k n x l)+f (group k n z l)-2*f (group k n y l) :=
      fun l _ => sub_nonneg.mpr <| hl _ (hK _ (hA hx) l) _ (hK _ (hA hy) l) _
        (hK _ (hA hz) l) (ee l)
    apply he _ (hK _ (hA hx) i) _ (hK _ (hA hy) i) _ (hK _ (hA hz) i) (ee i) _ j
    apply lt_of_le_of_lt (single_le_sum hi (mem_univ i))
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
    change g x + g z - 2 * g y < c
    linarith [hg' _ hx _ hy,hg' _ hz _ hy]
  rw [← hvT,← pow_mul,mul_comm n k]
  exact ha.trans (mul_le_mul (by rw [mul_div_assoc,add_comm]
                                 exact add_le_add_left
                                   (mul_le_mul_of_nonneg_left hL.le (by positivity)) 1)
    H measureReal_nonneg (by positivity))

variable [T2Space X]

lemma amplify (h : Staged R S) (hR : closeOn R E) (hS : IsOpen (region S))
    (hE : MeasurableSet E) (hr : 0 < r) (hv : r < volume.real E) :
    Packed E R S r := by
  induction h generalizing E with
  | done a =>
    refine ⟨1,one_pos,Set.univ.pi fun _ => E,
      MeasurableSet.univ_pi fun _ => hE, fun x hx i => hx i (Set.mem_univ _),?_,
      fun _ _ _ _ _ _ e i => a _ _ _ (e i)⟩
    rwa [pi_volume,pow_one,pow_one]
  | @read R S f hf hle _ ih =>
    obtain ⟨D,hD,hc,hf',hd⟩ := compact_readings hE hf hr.le hv
    have hR' := hR.mono hc.isClosed hD
    have hd' : closeOn (fun x y z => R x y z ∧ f x + f z ≤ 2*f y) D := by
      have hw := IsClosed.isClosed_le hR'
        ((hf'.comp continuous_fst.continuousOn (fun _ ha => ha.1.1)).add
         (hf'.comp continuous_snd.snd.continuousOn (fun _ ha => ha.1.2.2)))
        ((continuousOn_const (c := (2:ℝ))).mul
          (hf'.comp continuous_snd.fst.continuousOn (fun _ ha => ha.1.2.1)))
      unfold closeOn
      convert hw using 1
      ext
      simp [region,and_assoc]
    obtain ⟨n,hn,K,hm,hs,hv',he⟩ := ih hd' hS hc.measurableSet hd
    have : BorelSpace (Fin n → X) := Pi.borelSpace (X := fun _ => X)
    obtain ⟨A,hA,hcA,_,ha⟩ := compact_readings hm (measurable_const (a := (0:ℝ)))
      (pow_pos hr n).le hv'
    let g (x : Fin n → X) := ∑ i, f (x i)
    have hg : ContinuousOn g A := continuousOn_finsetSum _ fun i _ =>
      hf'.comp (continuous_apply i).continuousOn (fun _ hx => hs _ (hA hx) i)
    have def₁ (x y z : Fin n → X) (hx : every n R x y z) :
        2*g y ≤ g x + g z := by
      unfold g
      rw [← sum_add_distrib,mul_sum]
      exact sum_le_sum fun i _ => hle _ _ _ (hx i)
    have def₂ (x y z : Fin n → X) (hx : every n R x y z) (h' : g x+g z ≤ 2*g y) :
        every n (fun a b c => R a b c ∧ f a+f c ≤ 2*f b) x y z := by
      intro i
      refine ⟨hx i,?_⟩
      have hu (l) (_ : l ∈ Finset.univ) : 0 ≤ f (x l)+f (z l)-2*f (y l) :=
        sub_nonneg.mpr (hle _ _ _ (hx l))
      have ht := single_le_sum hu (mem_univ i)
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at ht
      unfold g at h'
      linarith
    obtain ⟨c,hc',hp⟩ := gap
      (hR'.power hcA.isClosed fun _ hx => hs _ (hA hx)) (open_every n hS) hg
      (fun x hx y hy z hz e h' => he _ (hA hx) _ (hA hy) _ (hA hz) (def₂ x y z e h'))
    obtain ⟨B,hB⟩ := hcA.exists_bound_of_continuousOn hg
    refine stack hn hcA.measurableSet (fun x hx i => hD <| hs _ (hA hx) i) hr ha
      (f := fun x => g x + |B|) (by unfold g; fun_prop) (B := 2*|B|)
      hc' ?_ ?_ ?_ (by positivity)
    · intro x hx
      have hv := hB x hx
      rw [Real.norm_eq_abs] at hv
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hv.trans <| le_abs_self _)
      constructor <;> linarith
    · intro x _ y _ z _ e
      linarith [def₁ x y z e]
    · intro x hx y hy z hz e hu
      exact hp x hx y hy z hz e (by linarith)

end Packing
end
end Shannon
