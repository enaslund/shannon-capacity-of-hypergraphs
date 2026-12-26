module

public import Shannon.ActiveRows
public import Shannon.ActiveSelect

@[expose] public section

/-! # Projection after a row map kills the lower space -/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {V : Global cap} {m d : ℕ} {t : ℝ} {X Y Z : Flag E} {R : Rows m E}

lemma same_ext {T : Space E} {x : E} (h : Dims d (T,adjoin T x)) (e : killed R T) :
    draw R (ext (T,adjoin T x)) = draw R x := by
  rcases cases_mem (x := x) (T := T) h.ext.1 with u|⟨v,hv,hv'⟩
  · exact (h.ext.2 u).elim
  rw [hv',map_add,show draw R v=0 from e hv,zero_add]

lemma killed_pair {T : Space E} {x y : E} (h : Dims d (pair T x y))
    (hx : killed R (adjoin T x)) (hy : killed R (adjoin T y)) :
    draw R (ext (pair T x y)) = 0 :=
  (same_ext h hx).trans (hy (here _ _))

lemma Edge.zero_sum (e : Edge X Y Z) (hx : Dims d X) (hy : Dims d Y) (hz : Dims d Z)
    (u : killed R X.1) (v : killed R Y.1) (w : killed R Z.1) :
    draw R (ext X) + draw R (ext Y) + draw R (ext Z) = 0 := by
  rcases e with ⟨T,x,y,z,t,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · rw [same_ext hx u,same_ext hy v,same_ext hz w,← map_add,← map_add,t,map_zero]
  · rw [killed_pair hx u v,killed_pair hy v w,killed_pair hz w u,add_zero,add_zero]

def zeroImage (x : Vector m) (R : Rows m E) (X : Flag E) :=
  killed R X.1 ∧ draw R (ext X) = x

theorem zero_mass {β : Type} {G : Model β} {L : β → Flag E} {s : Finset β} {w : β → ℝ}
    (m : ℕ) (h : System d G L s) (hw : ∀ i, 0 ≤ w i) (ht : Uniform E V d t) :
    Mass V G L s w (fun (R : Rows m E) X => killed R X.1)
      ((1/2^(d+1))^m * Points.price V m t) := by
  apply Mass.points h hw ht (zeroImage (m := m))
  · exact fun _ _ _ _ u => u.1
  · exact fun p _ hi => prob_image (h.dims hi) p
  · exact fun _ _ _ _ _ u v => u.2.symm.trans v.2
  · intro a x y z i j k hi hj hk u v w' e
    rw [← u.2,← v.2,← w'.2]
    exact e.zero_sum (h.dims hi) (h.dims hj) (h.dims hk) u.1 v.1 w'.1
  · positivity


theorem finite_points (V : Global cap) (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (m : ℕ) : Select V E 0 (1-1/2^m) (Points.price V m 0 /2^m) := by
  let χ (R : Rows m E) (T : Space E) := ¬killed R T
  refine ⟨Rows m E,inferInstance,inferInstance,χ,?_,?_⟩
  · intro T hT
    simp_rw [χ,ind_not,Finset.expect_sub_distrib,Fintype.expect_const,prob_killed _ hT]
    simp
  intro β G L s w h hw
  let Q (x : Vector m) (R : Rows m E) (X : Flag E) := zeroImage x R X ∧ x ≠ 0
  rw [div_eq_inv_mul,← one_div]
  apply Mass.nonzero h hw Q
  · intro a x i hi u e
    exact u.2 (u.1.2.symm.trans (e (h.dims hi).ext.1))
  · intro x hx i hi
    have eq (a : Rows m E) : Q x a (L i) ↔ zeroImage x a (L i) := and_iff_left hx
    simp_rw [eq]
    simpa only [zeroImage,Nat.zero_add,pow_one,div_pow,one_pow] using prob_image (h.dims hi) x
  · exact fun _ _ _ _ _ u v => u.1.2.symm.trans v.1.2
  · intro a x y z i j k hi hj hk u v w' e
    rw [← u.1.2,← v.1.2,← w'.1.2]
    exact e.zero_sum (h.dims hi) (h.dims hj) (h.dims hk) u.1.1 v.1.1 w'.1.1
  · positivity

theorem seven (V : Global cap) (E : Type) [AddCommGroup E] [Module F E] [Finite E] :
    Select V E 0 (1-1/128) (Points.price V 7 0 /128) := by
  have h := finite_points V E 7
  norm_num at h ⊢
  exact h

end Shannon.Layer.Active

