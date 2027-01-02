module

public import Shannon.Checks

@[expose] public section

namespace Shannon
noncomputable section
open MeasureTheory Finset

variable {m n s : ℕ} [p : Policy] {E : Set (Torus n)}

omit p in
lemma Staged.expose {X Y : Type} [MeasurableSpace X] {R S : Weak X}
    (h : Staged R S) (g : Y → X) (F : Finset Y) (hf : F.Nonempty) :
    ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, R (g x) (g y) (g z) → S (g x) (g y) (g z) := by
  classical
  induction h generalizing F with
  | done h =>
    obtain ⟨y,hy⟩ := hf
    exact ⟨y,hy,fun _ _ _ _ => h _ _ _⟩
  | read f _ ha _ ih =>
    obtain ⟨a,ha',ht⟩ := exists_max_image F (f ∘ g) hf
    obtain ⟨y,hy,hu⟩ := ih (F.filter fun x => f (g x) = f (g a))
      ⟨a,mem_filter.mpr ⟨ha',rfl⟩⟩
    obtain ⟨hy',e⟩ := mem_filter.mp hy
    refine ⟨y,hy',fun x hx z hz h => ?_⟩
    have h₁ : f (g x) ≤ f (g a) := ht x hx
    have h₂ : f (g z) ≤ f (g a) := ht z hz
    have h₃ := ha _ _ _ h
    exact hu x (mem_filter.mpr ⟨hx,by linarith⟩) z (mem_filter.mpr ⟨hz,by linarith⟩)
      ⟨h,by linarith⟩

lemma Tested.restrict_grid [NeZero m] (hm : p.split → Odd m) {R S : Weak (Torus n)}
    (h : Tested R S) (t : Torus n) :
    Staged (fun x y z : Fin n → ZMod m => R (grid t x) (grid t y) (grid t z))
      (fun x y z => S (grid t x) (grid t y) (grid t z)) := by
  induction h with
  | done a => exact .done fun _ _ _ => a _ _ _
  | read f hf a _ ih =>
    exact .read (f ∘ grid t) (measurable_of_finite _) (fun _ _ _ => a _ _ _) ih
  | check hs f hf B E he c b _ ih =>
    refine ih.weaken fun x y z h => ⟨h,fun hx => ?_⟩
    let v := f (grid t x) - f (grid t y)
    have hv : (2^B : ℕ) • v = 0 := by unfold v; rw [smul_sub,b _ _ _ h hx,sub_self]
    have hw : m • v = 0 := by
      unfold v
      rw [← map_sub,← map_nsmul,show m • (grid t x - grid t y) = 0 by
        ext i
        simp [Pi.smul_apply,grid,← map_sub,← map_nsmul,nsmul_eq_mul],map_zero]
    obtain ⟨a,b,e⟩ := ((Nat.coprime_two_left.mpr (hm hs)).pow_left B).isCoprime
    exact sub_eq_zero.mp (show v = 0 from by
      simpa only [one_smul,add_smul,mul_smul,natCast_zsmul,hv,hw,
        smul_zero,add_zero] using congrArg (fun u : ℤ => u • v) e.symm)

theorem Captures.coprime_grid [NeZero m] {q : ℕ} (h : Captures q E)
    (hc : q.Coprime m) (hm : p.split → Odd m) (t : Torus n) :
    Reducible (grid (m := m) t ⁻¹' E) := by
  have hr := Tested.restrict_grid hm h t
  intro L hL hl
  obtain ⟨y,hy,h⟩ := hr.expose id L hl
  refine ⟨y,hy,fun x hx z hz e => ?_⟩
  have eq := h x hx z hz ⟨hL hx,hL hy,hL hz,grid_ap t e⟩
  have a : x = y := grid_cancel hc t eq
  rw [a] at e ⊢
  exact (add_left_cancel e).symm

theorem Captures.on_grid [NeZero m] (h : Captures (2^s) E) (hm : Odd m) (t : Torus n) :
    Reducible (grid (m := m) t ⁻¹' E) :=
  h.coprime_grid ((Nat.coprime_two_left.mpr hm).pow_left s) (fun _ => hm) t

open Shannon.Dyadic

def copies (m P : ℕ) (R : Weak (Torus n)) : Weak (Torus (m*n)) :=
  fun x y z => ∀ j, R (P • groupT m n x j) (P • groupT m n y j) (P • groupT m n z j)

lemma Tested.guard {R S : Weak (Torus n)} (h : Tested R S) :
    ∃ B : ℕ, ∀ (k m : ℕ) (_ : 0 < k) (U : Finset (Digits k m)) (_ : EvenSteps U)
      (A : Set (Torus (m*n))), MeasurableSet A →
      ∃ K ⊆ A, MeasurableSet K ∧ proportion U ^ B * volume.real A ≤ volume.real K ∧
        Staged (fun x y z => inside K x y z ∧ copies m (2^k) R x y z)
          (copies m (2^k) S) := by
  induction h with
  | done a =>
    exact ⟨0, fun _ _ _ _ _ A ha => ⟨A,Set.Subset.rfl,ha,by simp,
      .done fun _ _ _ h j => a _ _ _ (h.2 j)⟩⟩
  | @read R S f hf a _ ih =>
    obtain ⟨B,ih⟩ := ih
    refine ⟨B,fun k m hk U hu A ha => ?_⟩
    obtain ⟨K,hK,hm,hv,hs⟩ := ih k m hk U hu A ha
    refine ⟨K,hK,hm,hv,?_⟩
    let T : Weak (Torus (m*n)) := fun x y z => inside K x y z ∧ copies m (2^k) R x y z
    let F (j : Fin m) (x : Torus (m*n)) := f ((2^k : ℕ) • groupT m n x j)
    have ht (j : Fin m) : Staged T fun x y z => F j x + F j z ≤ 2 * F j y :=
      .read (F j) (hf.comp ((stretch n (by positivity : 0 < 2^k)).measurable.comp
        ((measurable_pi_apply j).comp (groupT_preserves m n).measurable)))
        (fun x y z h => a _ _ _ (h.2 j)) (.done fun _ _ _ h => h.2)
    apply ((Staged.done (R := T) fun _ _ _ => id).both (Staged.all ht)).trans
    exact hs.weaken fun x y z h => ⟨h.1.1,fun j => ⟨h.1.2 j,h.2 j⟩⟩
  | @check R S _ f hf B E he c a _ ih =>
    obtain ⟨b,ih⟩ := ih
    refine ⟨b+B,fun k m hk U hu A ha => ?_⟩
    let P := 2^k
    let F (j : Fin m) (x : Torus (m*n)) := groupT m n x j
    let D (j : Fin m) := (fun x => P • F j x) ⁻¹' E
    let W (x : Torus (m*n)) : Torus m := fun j => (D j).indicator (fun x => f (F j x)) x
    have hw (j) : Measurable (fun x => W x j) := by
      have hj : Measurable (F j) := (measurable_pi_apply j).comp (groupT_preserves _ _).measurable
      exact (hf.comp hj).indicator (he.preimage ((stretch n (by unfold P; positivity)).measurable.comp hj))
    let g (i : Fin B) (x : Torus (m*n)) : Digits k m :=
      fun j => digit k (2^(i.val+1)*P) (W x j)
    have hg (i) : Measurable (g i) := Measurable.of_eval fun j =>
      (measurable_digit k (2^(i.val+1)*P)).comp (hw j)
    obtain ⟨L,hL,hl,hv,ht⟩ := bank U hg ha univ
    rw [card_univ,Fintype.card_fin] at hv
    obtain ⟨K,hK,hm,hv',hs⟩ := ih k m hk U hu L hl
    refine ⟨K,hK.trans hL,hm,?_,?_⟩
    · rw [pow_add,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hv (by unfold proportion; positivity)).trans hv'
    apply hs.weaken
    rintro x y z ⟨h,hR⟩
    have common (j) : (x ∈ D j ↔ y ∈ D j) ∧ (x ∈ D j ↔ z ∈ D j) := c _ _ _ (hR j)
    have hap : W x + W z = W y + W y := by
      funext j
      obtain ⟨hy,hz⟩ := common j
      have e : F j x + F j z = F j y + F j y :=
        congrFun (congrArg (groupT m n) h.2.2.2) j
      by_cases hx : x ∈ D j
      · simp [W,hx,hy.mp hx,hz.mp hx,← map_add,e]
      simp [W,hx,mt hy.mpr hx,mt hz.mpr hx]
    have eq : P • W x = P • W y := by
      apply recover (B := B) hk (dvd_refl P) hu hap
      · intro i hi
        obtain ⟨t,ht⟩ := ht ⟨i,hi⟩ (mem_univ _)
        exact ⟨t,ht _ (hK h.1),ht _ (hK h.2.1),ht _ (hK h.2.2.1)⟩
      funext j
      obtain ⟨hy,_⟩ := common j
      by_cases hx : x ∈ D j
      · have e := a _ _ _ (hR j) hx
        rw [map_nsmul,map_nsmul] at e
        simpa only [Pi.smul_apply,W,Set.indicator_of_mem hx,Set.indicator_of_mem (hy.mp hx),
          mul_smul] using e
      simp [W,hx,mt hy.mpr hx]
    refine ⟨h,fun j => ⟨hR j,fun hx => ?_⟩⟩
    rw [map_nsmul,map_nsmul]
    change x ∈ D j at hx
    simpa only [Pi.smul_apply,W,Set.indicator_of_mem hx,
      Set.indicator_of_mem ((common j).1.mp hx)] using congrFun eq j

end
end Shannon

