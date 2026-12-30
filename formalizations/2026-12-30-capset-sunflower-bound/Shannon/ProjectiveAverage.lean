module

public import Shannon.ProjectiveBasis
public import Shannon.ProjectivePrice
public import Shannon.ActiveReduction

@[expose] public section

/-!
# Projecting one-dimensional lowers

A uniform linear map sends any two independent vectors to a uniform
pair. Keep just the pairs in the finite signed construction. Each
retained fiber is independent. Averaging the fiber weights before
valuing their quotient gives a full selector at rank one.
-/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {ι D : Type} [Fintype ι] [AddCommGroup D] [Module F D]

omit [Fintype ι] in
private lemma project_vectors {x : Label (ι → F)} (hx : distinct x) (u : Label D) :
    ∃ f : (ι → F) →ₗ[F] D, Prod.map f f x = u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.1
  have hi' : x.1 i = 1 := ((show ∀ t : F, t=0 ∨ t=1 by decide) _).resolve_left hi
  have h : ∃ j, x.2 j + x.1 j * x.2 i = 1 := by
    by_contra! g
    have e : ∀ j, x.2 j = x.1 j * x.2 i := by
      intro j
      exact (show ∀ a b : F, a+b≠1 → a=b by decide) _ _ (g j)
    rcases (show ∀ a : F, a=0 ∨ a=1 by decide) (x.2 i) with t|t
    · exact hx.2.1 (funext fun j => by simp [e j,t])
    · exact hx.2.2 (funext fun j => by simp [e j,t])
  obtain ⟨j,hj⟩ := h
  let a : Form (ι → F) := LinearMap.proj i
  let b : Form (ι → F) := LinearMap.proj j + x.1 j • a
  let f := a.smulRight u.1 + b.smulRight (u.2 + x.2 i • u.1)
  have e : b x.1 = 0 := by simp [b,a,hi',double]
  have t : b x.2 = 1 := by simpa [b,a] using hj
  refine ⟨f,Prod.ext ?_ ?_⟩
  · change f x.1 = u.1
    simp [f,e,show a x.1=1 from hi']
  · change f x.2 = u.2
    rw [show f x.2 = a x.2 • u.1 + b x.2 • (u.2 + x.2 i • u.1) from rfl,t,one_smul,
      show a x.2 = x.2 i from rfl,add_left_comm,double,add_zero]

variable [Fintype D]

private lemma chance {x : Label (ι → F)} (hx : distinct x) (u : Label D) :
    (𝔼 f : (ι → F) →ₗ[F] D, ind (Prod.map f f x = u)) = 1 / (Fintype.card D : ℝ)^2 := by
  let s (f : (ι → F) →ₗ[F] D) : Label D := Prod.map f f x
  let N (y : Label D) := ∑ f : (ι → F) →ₗ[F] D, ind (s f = y)
  have same (y : Label D) : N 0 = N y := by
    obtain ⟨g,hg⟩ := project_vectors hx y
    refine Fintype.sum_equiv (Equiv.addRight g) _ _ (fun f => ?_)
    have e : s (f+g) = s f + y := by rw [← hg]; rfl
    change ind (s f = 0) = ind (s (f+g) = y)
    simp [e]
  have card : (Fintype.card D : ℝ)^2 * N u = (Fintype.card ((ι → F) →ₗ[F] D) : ℝ) := by
    calc
      _ = ∑ _ : Label D, N u := by simp [Label,Fintype.card_prod,pow_two]
      _ = ∑ y : Label D, N y := Finset.sum_congr rfl fun y _ => (same u).symm.trans (same y)
      _ = _ := by
        have e (f : (ι → F) →ₗ[F] D) : ∑ y : Label D, ind (s f = y) = 1 := by
          rw [Finset.sum_eq_single (s f)]
          · simp [ind]
          · exact fun y _ hy => by simp [ind,Ne.symm hy]
          · simp
        unfold N
        rw [Finset.sum_comm]
        simp [e]
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ]
  change N u / (Fintype.card ((ι → F) →ₗ[F] D) : ℝ) = _
  have a : 0 < (Fintype.card ((ι → F) →ₗ[F] D) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have b : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_div_iff a.ne' (pow_pos b 2).ne',mul_comm,one_mul,card]

variable {T : Graph} {V : Global T} {β : Type} {G : Model β} {s : Finset β}
   {L : β → Flag (ι → F)} {w : β → ℝ}

private lemma average (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i)
    (t : Finset (Label D)) (ht : ∀ a ∈ t, distinct a) [Nonempty t] :
    value V (flags D) t / (Fintype.card D : ℝ)^2 * (∑ i ∈ s, w i) ≤ cost V G w s := by
  choose u hu using fun i : s => choose_basis (h.dims i.property)
  let M := block G s
  let v (i : s) := w i.val
  let Γ := (ι → F) →ₗ[F] D
  let r (f : Γ) (i : s) := Prod.map f f (u i)
  let group (f : Γ) (a : t) := Finset.univ.filter (fun i => r f i = a.val)
  let W (f : Γ) (a : t) := ∑ i ∈ group f a, v i
  have pos (i : s) : 0 ≤ v i := hw _
  have nn (f : Γ) (a : t) : 0 ≤ W f a := Finset.sum_nonneg fun i _ => pos i
  have reads (f : Γ) (i j k : s) (e : M.H i j k) :
      (i=j ∧ j=k) ∨ link (r f i) (r f j) (r f k) := by
    rcases h.edges i.property j.property k.property e with ⟨p,q⟩|e|e
    · exact .inl ⟨Subtype.ext p,Subtype.ext q⟩
    · exact .inr ((of_edge (hu i) (hu j) (hu k) e).map f.toAddMonoidHom)
    have d := (of_edge (hu i) (hu k) (hu j) e).map f.toAddMonoidHom
    rcases d with ⟨p,q,d⟩|d|d
    · exact .inr (.inl ⟨q,p,by rw [add_right_comm]; exact d⟩)
    · exact .inr (.inr (.inr d))
    · exact .inr (.inr (.inl d))
  have bound (f : Γ) : (block (flags D) t).price V (W f) ≤ cost V G w s := by
    change _ ≤ M.price V v
    rw [← cost_univ V M v]
    apply quotient V M v _ _ (group f) _ pos (fun _ => Finset.subset_univ _)
    · intro a b c i j k hi hj hk e
      have q : (flags D).H (r f i) (r f j) (r f k) := by
        rcases reads f i j k e with ⟨rfl,rfl⟩|d
        · exact (flags _).diag _
        · exact .inr d
      rwa [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,(Finset.mem_filter.mp hk).2] at q
    · intro a
      unfold W
      rw [← Finset.sum_coe_sort]
      apply free V _ _ (fun _ => pos _)
      intro i j k e
      rcases reads f i j k e with p|d
      · exact ⟨Subtype.ext p.1,Subtype.ext p.2⟩
      rw [(Finset.mem_filter.mp i.property).2,(Finset.mem_filter.mp j.property).2,
        (Finset.mem_filter.mp k.property).2] at d
      exact ((ht a a.property).irrefl d).elim
  let m := (∑ i ∈ s, w i) / (Fintype.card D : ℝ)^2
  have avg (a : t) : (𝔼 f, W f a) = m := by
    have e (f : Γ) : W f a = ∑ i : s, ind (r f i = a.val) * v i := by
      simp [W,group,Finset.sum_filter,ind,ite_mul]
    simp_rw [e,Finset.expect_sum_comm,← Finset.expect_mul]
    simp_rw [show ∀ i, (𝔼 f, ind (r f i = a.val)) = 1/(Fintype.card D : ℝ)^2 from
      fun i => chance (hu i).distinct a.val]
    rw [← Finset.mul_sum]
    unfold v m
    rw [Finset.sum_coe_sort,one_div,div_eq_inv_mul]
  have pm := price_mean V (block (flags D) t) W nn
  have hm : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i _ => hw i) (sq_nonneg _)
  rw [show (fun a => 𝔼 f, W f a) = fun _ : t => m * 1 by simp [avg],
    Model.scale _ V _ hm] at pm
  refine le_trans ?_ (pm.trans ((mean_le bound).trans (Fintype.expect_const _).le))
  change _ ≤ m * value V (flags D) t
  unfold m
  exact le_of_eq (by ring)

theorem select (V : Global T) (ι : Type) [Fintype ι] (E : Type)
    [AddCommGroup E] [Module F E] [Fintype E] [Nontrivial E] :
    Valued (E := ι → F) (γ := Unit) V 1 (fun _ _ => True)
      (rays V E / (Fintype.card (F × E) : ℝ)^2) := by
  intro β G L s w h hw
  have eq : keep L s (fun _ => True) = s := by simp [keep]
  simp only [eq,Fintype.expect_const]
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  have : Nonempty (domain E) :=
    ⟨⟨((0,x),1,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [valid,distinct,hx]⟩⟩⟩
  exact average h hw (domain E) (fun _ h => (Finset.mem_filter.mp h).2.2)

end Shannon.Layer.Active.Projective
