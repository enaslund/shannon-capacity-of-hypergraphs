module

public import Shannon.ActiveMass

@[expose] public section

/-! # Uniform random maps on binary flags -/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev Rows (m : ℕ) (E : Type) [AddCommGroup E] [Module F E] := Fin m → Form E

variable {E : Type} [AddCommGroup E] [Module F E] {m d : ℕ}
  {X : Flag E} {T : Space E} {x y : E}

def draw (R : Rows m E) : E →ₗ[F] Vector m := LinearMap.pi R
def killed (R : Rows m E) (T : Space E) : Prop := T ≤ (draw R).ker

lemma killed_iff {R : Rows m E} : killed R T ↔ ∀ i, ¬hit (R i) T := by
  constructor
  · intro h i g
    exact g fun x hx => congrFun (show draw R x = 0 from h hx) i
  · intro h x hx
    exact funext fun i => miss (h i) hx

lemma killed.mono {R : Rows m E} {U : Space E} (h : killed R U) (e : T ≤ U) :
    killed R T := e.trans h

lemma draw_add (R S : Rows m E) (x : E) : draw (R+S) x = draw R x + draw S x := rfl

lemma realize (hx : x ∉ T) (p : Vector m) :
    ∃ R : Rows m E, killed R T ∧ draw R x = p := by
  obtain ⟨a,ha,ht⟩ := Submodule.exists_le_ker_of_notMem hx
  have he : a x = 1 := ((show ∀ u : F, u=0 ∨ u=1 by decide) _).resolve_left ha
  refine ⟨fun i => p i • a,?_,?_⟩
  · intro y hy
    funext i
    change p i * a y = 0
    rw [show a y = 0 from ht hy,mul_zero]
  · funext i
    change p i * a x = p i
    rw [he,mul_one]

lemma realize_pair (hx : x ≠ 0) (hy : y ∉ adjoin ⊥ x) (u v : Vector m) :
    ∃ R : Rows m E, draw R x = u ∧ draw R y = v := by
  obtain ⟨R,_,hu⟩ := realize (T := ⊥) hx u
  obtain ⟨S,hs,hv⟩ := realize hy (v - draw R y)
  exact ⟨R+S,by rw [draw_add,hu,show draw S x=0 from hs (here _ _),add_zero],
    by rw [draw_add,hv,add_sub_cancel]⟩

variable [Finite E]

lemma Dims.extension (h : Dims d X) : ∃ q ∈ X.2, q ∉ X.1 := by
  by_contra! hn
  have e := Submodule.finrank_mono (show X.2 ≤ X.1 from fun _ hx => hn _ hx)
  rw [h.2.1,h.2.2] at e
  omega

def ext (X : Flag E) : E :=
  if h : ∃ q ∈ X.2, q ∉ X.1 then h.choose else 0

lemma Dims.ext (h : Dims d X) : Active.ext X ∈ X.2 ∧ Active.ext X ∉ X.1 := by
  rw [Active.ext,dite_eq_left h.extension]
  exact h.extension.choose_spec

lemma dims_adjoin {x : E} (h : Dims d X) (hm : x ∈ X.2) (hn : x ∉ X.1) :
    adjoin X.1 x = X.2 := by
  apply Submodule.eq_of_le_of_finrank_eq (adjoin_le h.1 hm)
  have hz : x ≠ 0 := fun he => hn (he.symm ▸ X.1.zero_mem)
  have t := Submodule.finrank_sup_add_finrank_inf_eq X.1 (F ∙ x)
  rw [(Submodule.disjoint_span_singleton_of_notMem hn).eq_bot,finrank_span_singleton hz] at t
  simpa [adjoin,h.2.1,h.2.2] using! t

lemma Dims.adjoin (h : Dims d X) : Flags.adjoin X.1 (Active.ext X) = X.2 :=
  dims_adjoin h h.ext.1 h.ext.2


lemma prob_killed (m : ℕ) (h : Module.finrank F T = d) :
    𝔼 R : Rows m E, ind (killed R T) = (1/2^d)^m := by
  have eq (R : Rows m E) : ind (killed R T) = ∏ i, ind (¬ hit (R i) T) := by
    rw [killed_iff]
    by_cases e : ∀ i, ¬hit (R i) T
    · simp [ind,e]
    rw [ind,ite_eq_right e]
    push Not at e
    obtain ⟨i,hi⟩ := e
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind,hi])).symm
  have key : (∏ _i : Fin m, ∑ a : Form E, ind (¬hit a T)) =
      ∑ R : Rows m E, ∏ i, ind (¬hit (R i) T) :=
    Fintype.prod_sum (fun (_ : Fin m) (a : Form E) => ind (¬hit a T))
  simp_rw [eq]
  rw [Fintype.expect_eq_sum_div_card,← key,← prob_miss h,Fintype.expect_eq_sum_div_card]
  simp [Rows,div_pow]

lemma prob_image (h : Dims d X) (p : Vector m) :
    𝔼 R : Rows m E, ind (killed R X.1 ∧ draw R (ext X) = p) = (1/2^(d+1))^m := by
  obtain ⟨S,hs,hp⟩ := realize h.ext.2 p
  rw [← prob_killed m h.2.2]
  refine Fintype.expect_equiv (Equiv.addRight (-S)) _ _ fun R => ?_
  change _ = ind (killed (R + -S) X.2)
  rw [← h.adjoin]
  have eq (x : E) : draw (R + -S) x = draw R x - draw S x := by rw [sub_eq_add_neg]; rfl
  congr 1
  apply propext
  constructor

  · rintro ⟨u,e⟩
    apply adjoin_le
    · intro v hv
      change draw (R + -S) v = 0
      rw [eq,show draw R v = 0 from u hv,show draw S v=0 from hs hv,sub_self]
    · change draw (R + -S) (ext X) = 0
      rw [eq,hp,e,sub_self]
  · intro u
    constructor
    · intro v hv
      have hv' : draw (R + -S) v = 0 := u (le_adjoin _ _ hv)
      rwa [eq,show draw S v=0 from hs hv,sub_zero] at hv'
    · have e : draw (R + -S) (ext X) = 0 := u (here _ _)
      rwa [eq,hp,sub_eq_zero] at e

lemma images_uniform {D : Type} [Fintype D] [Nonempty D] (f : D → ℝ)
    (F : Rows m E → D) (h : ∀ p q : D, ∃ S, ∀ R, F R = p ↔ F (R + S) = q) :
    𝔼 R, f (F R) = 𝔼 x, f x := by
  let g (p : D) := 𝔼 R, ind (F R = p)
  let q : D := Classical.arbitrary _
  have same (p : D) : g p = g q := by
    obtain ⟨S,hs⟩ := h p q
    exact Fintype.expect_equiv (Equiv.addRight S) _ _ fun R => congrArg ind (propext (hs R))
  have total : (∑ p, g p) = 1 := by
    unfold g
    rw [← Finset.expect_sum_comm]
    simp [ind]
  have c : g q = 1 / Fintype.card D := by
    have e : (∑ p, g p) = ∑ _p : D, g q := Finset.sum_congr rfl (fun p _ => same p)
    rw [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
    rw [eq_div_iff (by positivity),mul_comm,total]

  have e (R : Rows m E) : f (F R) = ∑ p, ind (F R=p) * f p := by simp [ind]
  simp_rw [e]
  rw [Finset.expect_sum_comm,Fintype.expect_eq_sum_div_card,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.expect_mul,show (𝔼 R, ind (F R=p)) = _ from (same p).trans c]
  ring

lemma images_pair (hx : x ≠ 0) (hy : y ∉ adjoin ⊥ x) (f : Vector m × Vector m → ℝ) :
    𝔼 R : Rows m E, f (draw R x, draw R y) = 𝔼 p, f p := by
  refine images_uniform f (fun R => (draw R x,draw R y)) ?_
  rintro ⟨u,v⟩ ⟨u',v'⟩
  obtain ⟨S,h₁,h₂⟩ := realize_pair hx hy (u'-u) (v'-v)
  refine ⟨S,fun R => ?_⟩
  simp only [draw_add,h₁,h₂,Prod.mk.injEq]
  rw [add_comm (draw R x),add_comm (draw R y)]
  simp [sub_add_eq_add_sub,sub_eq_iff_eq_add,add_comm]
  rw [add_comm u u',add_comm v v',add_right_inj,add_right_inj]

end Shannon.Layer.Active

