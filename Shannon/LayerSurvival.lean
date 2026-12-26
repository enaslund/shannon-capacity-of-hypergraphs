module

public import Shannon.LayerBase

@[expose] public section

/-!
# A finite experiment for the stopping inequality

Choose a uniform automorphism of the ambient binary space, then reveal
the coordinates in a fixed order. When the upper image first reaches
rank d, the kernel inside that upper space has dimension three. A second
average over linear forms, using a change of variables preserving the
upper space, guarantees success on at least seven eighths of the trials.
-/

noncomputable section

namespace Shannon.Layer

open Flags
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]

local instance dualType : Fintype (E →ₗ[F] F) := by
  letI : Fintype E := Fintype.ofFinite E
  exact Fintype.ofInjective (fun f : E →ₗ[F] F => (f : E → F)) DFunLike.coe_injective

scoped instance autoType : Fintype (E ≃ₗ[F] E) := by
  letI : Fintype E := Fintype.ofFinite E
  exact Fintype.ofInjective (fun f : E ≃ₗ[F] E => (f : E → E)) DFunLike.coe_injective

/-- The eight restrictions to a three-space occur equally often. -/
private lemma dual_average (D : Space E) (hd : Module.finrank F D = 3) :
    ∑ f : E →ₗ[F] F, (if f.comp D.subtype ≠ 0 then (1:ℝ) else 0) =
      7 / 8 * Fintype.card (E →ₗ[F] F) := by
  let r (f : E →ₗ[F] F) := f.comp D.subtype
  let N (h : D →ₗ[F] F) := ∑ f : E →ₗ[F] F, if r f = h then (1:ℝ) else 0
  have same (h : D →ₗ[F] F) : N 0 = N h := by
    obtain ⟨g,hg⟩ := h.exists_extend
    refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun f => ?_
    change (if r f = 0 then (1:ℝ) else 0) = if r (f+g) = h then 1 else 0
    have e : r (f+g) = r f + h := by rw [← hg]; rfl
    simp [e]
  have card : Fintype.card (D →ₗ[F] F) = 8 := by
    rw [Module.card_eq_pow_finrank (K := F), Module.finrank_linearMap,
      Module.finrank_self,hd]
    norm_num [F,ZMod.card]
  have total : 8 * N 0 = (Fintype.card (E →ₗ[F] F) : ℝ) := by
    calc
      _ = ∑ _ : D →ₗ[F] F, N 0 := by simp [card]
      _ = ∑ h : D →ₗ[F] F, N h := Finset.sum_congr rfl fun h _ => same h
      _ = _ := by unfold N; rw [Finset.sum_comm]; simp
  have he : ∑ f : E →ₗ[F] F, (if r f ≠ 0 then (1:ℝ) else 0) =
      (Fintype.card (E →ₗ[F] F) : ℝ) - N 0 := by
    rw [eq_sub_iff_add_eq]
    unfold N
    rw [← Finset.sum_add_distrib]
    rw [← show (∑ _ : E →ₗ[F] F, (1:ℝ)) = (Fintype.card (E →ₗ[F] F) : ℝ) by simp]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : r f = 0 <;> simp [h]
  change ∑ f : E →ₗ[F] F, (if r f ≠ 0 then (1:ℝ) else 0) = _
  linarith

private lemma rank_nullity (U : Space E) {W : Type} [AddCommGroup W] [Module F W]
    (Q : E →ₗ[F] W) :
    Module.finrank F (U.map Q) + Module.finrank F (U ⊓ Q.ker : Space E) =
      Module.finrank F U := by
  have h := (Q.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq U,Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

/-- A sequence of projections revealing at most one new row per step. -/
structure Scan (Q : ℕ → E →ₗ[F] E) : Prop where
  nested : Antitone (fun n => (Q n).ker)
  empty : Q 0 = 0
  full : ∃ n, (Q n).ker = ⊥
  row : ∀ n, ∃ f : E →ₗ[F] F, (Q (n+1)).ker = (Q n).ker ⊓ f.ker

def trial (Q : ℕ → E →ₗ[F] E) (s : E ≃ₗ[F] E) (n : ℕ) : E →ₗ[F] E :=
  (Q n).comp s.toLinearMap

variable {Q : ℕ → E →ₗ[F] E} {d : ℕ} {U W : Space E}

omit [Finite E] in
theorem Scan.changed (h : Scan Q) (s : E ≃ₗ[F] E) : Scan (trial Q s) where
  nested := by
    intro m n hmn v hv
    exact h.nested hmn (show s v ∈ (Q n).ker from hv)
  empty := by simp [trial,h.empty]
  full := by
    obtain ⟨n,hn⟩ := h.full
    refine ⟨n,?_⟩
    rw [trial,LinearMap.ker_comp,hn]
    exact LinearMap.ker_eq_bot.mpr s.injective
  row n := by
    obtain ⟨f,hf⟩ := h.row n
    exact ⟨f.comp s.toLinearMap,by simp [trial,LinearMap.ker_comp,hf,Submodule.comap_inf]⟩

private lemma Scan.stop (h : Scan Q) (hw : Module.finrank F W = d+3) :
    ∃ n, (∀ m < n, Module.finrank F (W.map (Q m)) < d) ∧
      Module.finrank F (W.map (Q n)) = d ∧ Module.finrank F (W ⊓ (Q n).ker : Space E) = 3 := by
  have ex : ∃ n, d ≤ Module.finrank F (W.map (Q n)) := by
    obtain ⟨n,hn⟩ := h.full
    have e := rank_nullity W (Q n)
    rw [hn,inf_bot_eq,finrank_bot,hw] at e
    exact ⟨n,by omega⟩
  let t := Nat.find ex
  have first : ∀ m < t, Module.finrank F (W.map (Q m)) < d :=
    fun m hm => lt_of_not_ge (Nat.find_min ex hm)
  have exact_t : Module.finrank F (W.map (Q t)) = d := by
    refine le_antisymm ?_ (Nat.find_spec ex)
    cases e : t with
    | zero => rw [h.empty,Submodule.map_zero,finrank_bot]; omega
    | succ m =>
      obtain ⟨f,hf⟩ := h.row m
      have a := rank_nullity W (Q m)
      have b := rank_nullity W (Q (m+1))
      rw [hf,←inf_assoc] at b
      have c := rank_nullity (W ⊓ (Q m).ker) f
      have l := ((W ⊓ (Q m).ker : Space E).map f).finrank_le
      rw [Module.finrank_self] at l
      have hm := first m (by omega)
      omega
  exact ⟨t, first,exact_t, by have e := rank_nullity W (Q t); omega⟩

/-- A change of variables preserving W and sending U into a prescribed
hyperplane, whenever the defining form is nonzero on W. -/
private lemma changes (δ : E →ₗ[F] F) (hd : U ≤ δ.ker) (he : ∃ e ∈ W, δ e = 1) :
    ∃ T : (E →ₗ[F] F) → (E ≃ₗ[F] E), ∀ f, ¬ W ≤ f.ker →
      W.map (T f).toLinearMap = W ∧ U.map (T f).toLinearMap ≤ f.ker := by
  refine Classical.axiomOfChoice (r := fun (f : E →ₗ[F] F) (s : E ≃ₗ[F] E) =>
    ¬ W ≤ f.ker → W.map s.toLinearMap = W ∧ U.map s.toLinearMap ≤ f.ker) ?_
  intro f
  by_cases h : W ≤ f.ker
  · exact ⟨1,fun hn => (hn h).elim⟩
  obtain ⟨e,hem,hee⟩ := he
  have nz : ∃ x ∈ W, f x ≠ 0 := by
    by_contra! hn
    exact h (fun _ hx => hn _ hx)
  obtain ⟨x,hx,hn⟩ := nz
  have bit : ∀ u : F, u = 0 ∨ u = 1 := by decide
  have fx := (bit _).resolve_left hn
  obtain ⟨v,hv,hδ,hf⟩ : ∃ v ∈ W, δ v = 1 ∧ f v = 1 := by
    rcases bit (f e) with he | he
    · rcases bit (δ x) with ha | ha
      · exact ⟨x+e,W.add_mem hx hem,by simp [ha,hee],by simp [fx,he]⟩
      · exact ⟨x,hx,ha,fx⟩
    · exact ⟨e,hem,hee,he⟩
  have hz : (δ-f) v = 0 := by simp [hδ,hf]
  let T := LinearEquiv.transvection hz
  refine ⟨T,fun _ => ⟨?_,?_⟩⟩
  · refine Submodule.eq_of_le_of_finrank_eq ?_ (T.finrank_map_eq W)
    rintro _ ⟨a,ha,rfl⟩
    exact W.add_mem ha (W.smul_mem _ hv)
  · rintro _ ⟨a,ha,rfl⟩
    change f (a + (δ-f) a • v) = 0
    have h₀ : δ a = 0 := hd ha
    simp [h₀,hf]
    exact (show ∀ x : F, x+x=0 by decide) _

def kept (Q : ℕ → E →ₗ[F] E) (d : ℕ) (U W : Space E) : Prop :=
  ∃ n, Retained Q d n U W

private lemma kept_of_change {s : E ≃ₗ[F] E} {f : E →ₗ[F] F} {n : ℕ}
    (hu : Module.finrank F U = d+2) (sub : U ≤ W)
    (first : ∀ m < n, Module.finrank F (W.map (Q m)) < d)
    (stop : Module.finrank F (W.map (Q n)) = d)
    (dim : Module.finrank F (W ⊓ (Q n).ker : Space E) = 3)
    (hn : f.comp (W ⊓ (Q n).ker : Space E).subtype ≠ 0)
    (hw : W.map s.toLinearMap = W) (hf : U.map s.toLinearMap ≤ f.ker) :
    kept (trial Q s) d U W := by
  have inc : U.map s.toLinearMap ≤ W :=
    (Submodule.map_mono sub).trans_eq hw
  have strict : U.map s.toLinearMap ⊓ (Q n).ker < W ⊓ (Q n).ker := by
    refine lt_of_le_not_ge (inf_le_inf_right _ inc) ?_
    intro h
    apply hn
    exact LinearMap.ext fun v => hf (Submodule.mem_inf.mp (h v.property)).1
  have dim' := Submodule.finrank_lt_finrank_of_lt strict
  have r := rank_nullity (U.map s.toLinearMap) (Q n)
  rw [s.finrank_map_eq,hu] at r
  have e : (U.map s.toLinearMap).map (Q n) = W.map (Q n) := by
    have l := Submodule.map_mono (f := Q n) inc
    apply Submodule.eq_of_le_of_finrank_eq l
    have l' := Submodule.finrank_mono l
    omega
  refine ⟨n,?_,?_,?_⟩
  · intro m hm
    rw [trial,Submodule.map_comp]
    exact (Submodule.finrank_mono (Submodule.map_mono inc)).trans_lt (first m hm)
  · rwa [trial,Submodule.map_comp,e]
  · rw [trial,Submodule.map_comp,Submodule.map_comp,hw,e]

set_option maxHeartbeats 900000 in
/-- Finite version of the stopping probability estimate. -/
theorem survival (h : Scan Q) (hu : Module.finrank F U = d+2)
    (hw : Module.finrank F W = d+3) (sub : U ≤ W)
    (δ : E →ₗ[F] F) (hd : U ≤ δ.ker) (he : ∃ e ∈ W, δ e = 1) :
    7 / 8 * (Fintype.card (E ≃ₗ[F] E) : ℝ) ≤
    ∑ s : E ≃ₗ[F] E, if kept (trial Q s) d U W then (1:ℝ) else 0 := by
  obtain ⟨T,hT⟩ := changes δ hd he
  let a (s : E ≃ₗ[F] E) := if kept (trial Q s) d U W then (1:ℝ) else 0
  let N := (Fintype.card (E →ₗ[F] F) : ℝ)
  have step (s : E ≃ₗ[F] E) : 7/8*N ≤ ∑ f, a (s * T f) := by
    obtain ⟨n,first,stop,dim⟩ := (h.changed s).stop hw
    let D := W ⊓ (trial Q s n).ker
    refine (dual_average D dim).symm.le.trans (Finset.sum_le_sum fun f _ => ?_)
    split
    · rename_i hn
      have hne : ¬ W ≤ f.ker := fun hw' =>
        hn (LinearMap.ext fun v => hw' (Submodule.mem_inf.mp v.property).1)
      obtain ⟨h₁,h₂⟩ := hT f hne
      have hk : kept (trial Q (s * T f)) d U W :=
        kept_of_change (s := T f) (Q := trial Q s) (n := n) (f := f) hu sub first stop dim hn h₁ h₂
      simp [a,hk]
    · unfold a
      split <;> norm_num
  have all := Finset.sum_le_sum (s := Finset.univ) fun s _ => step s
  rw [Finset.sum_comm] at all
  have e (f : E →ₗ[F] F) : (∑ s, a (s * T f)) = ∑ s, a s :=
    Equiv.sum_comp (Equiv.mulRight (T f)) a
  simp only [e,Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at all
  have hN : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ hN
  change _ ≤ N * ∑ s, a s
  rw [show N * (7 / 8 * (Fintype.card (E ≃ₗ[F] E) : ℝ)) =
    Fintype.card (E ≃ₗ[F] E) * (7/8*N) by ring]
  exact all
variable {ι : Type} [Fintype ι]

def prefixRows (n : ℕ) : (ι → F) →ₗ[F] (ι → F) where
  toFun x i := if (Fintype.equivFin ι i).val < n then x i else 0
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro c x
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

private lemma prefix_zero {n : ℕ} {x : ι → F} :
    x ∈ (prefixRows n).ker ↔ ∀ i, (Fintype.equivFin ι i).val < n → x i = 0 := by
  rw [LinearMap.mem_ker]
  simp [prefixRows,funext_iff]

theorem scan : Scan (prefixRows (ι := ι)) where
  nested := by
    intro m n hmn x hx
    exact prefix_zero.mpr fun i hi => prefix_zero.mp hx i (hi.trans_le hmn)
  empty := by ext; simp [prefixRows]
  full := by
    refine ⟨Fintype.card ι,LinearMap.ker_eq_bot'.mpr (fun x hx => ?_)⟩
    exact funext fun i => prefix_zero.mp (LinearMap.mem_ker.mpr hx) i (Fin.isLt _)
  row n := by
    by_cases h : n < Fintype.card ι
    · let i := (Fintype.equivFin ι).symm ⟨n,h⟩
      have hi : (Fintype.equivFin ι i).val = n := by simp [i]
      refine ⟨LinearMap.proj i,?_⟩
      ext x
      rw [Submodule.mem_inf,prefix_zero,prefix_zero]
      change _ ↔ _ ∧ x i = 0
      constructor
      · exact fun hx => ⟨fun j hj => hx j (by omega),hx i (by omega)⟩
      · rintro ⟨hx,he⟩ j hj
        rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e | e
        · rwa [show j = i from (Fintype.equivFin ι).injective (Fin.ext (e.trans hi.symm))]
        exact hx j e
    · refine ⟨0,?_⟩
      ext x
      rw [Submodule.mem_inf,prefix_zero,prefix_zero]
      constructor
      · exact fun hx => ⟨fun j hj => hx j (by omega),LinearMap.mem_ker.mpr rfl⟩
      · exact fun ⟨hx,_⟩ j _ => hx j ((Fin.isLt _).trans_le (not_lt.mp h))

theorem proper_at {U W : Space (ι → F)} {Q : ℕ → (ι → F) →ₗ[F] (ι → F)} {n : ℕ}
    (hu : Module.finrank F U = d+2) (hw : Module.finrank F W = d+3) (sub : U ≤ W)
    (h : Retained Q d n U W) :
    Proper (U ⊓ (Q n).ker, W ⊓ (Q n).ker) := by
  refine ⟨inf_le_inf_right _ sub,?_,?_⟩
  · have he := rank_nullity U (Q n)
    rw [h.stop,hu] at he
    exact Nat.add_left_cancel he
  · have he := rank_nullity W (Q n)
    rw [h.same,h.stop,hw] at he
    exact Nat.add_left_cancel he

end Shannon.Layer
