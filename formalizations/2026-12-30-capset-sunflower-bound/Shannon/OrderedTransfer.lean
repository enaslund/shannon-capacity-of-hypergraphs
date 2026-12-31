module

public import Shannon.LayerQuotient
public import Shannon.Contacts

@[expose] public section

/-!
# Ordered transfer

When the only crossings between two parts use a pair of specified
vertices of the second part, one auxiliary ordered digit lets us
charge the first part and average two restrictions of the second.
-/

noncomputable section
namespace Shannon.Layer
open Tensor Target Axial
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type} {T : Graph} {V : Global T} {G : Model ι} {w : ι → ℝ}
  {s a b c : Finset ι}

structure Symm (G : Model ι) : Prop where
  rot : ∀ {i j k}, G.H i j k → G.H j k i
  swap : ∀ {i j k}, G.H i j k → G.H j i k

def Apart (G : Model ι) (a b c : Finset ι) : Prop :=
  ∀ ⦃i j k⦄, i ∈ a → j ∈ b → k ∈ c → G.H i j k → False

lemma sum_cost (V : Global T) (hw : ∀ i, 0 ≤ w i) (ha : a ⊆ s) (hb : b ⊆ s)
    (h : Symm G) (l : Apart G a a b) (r : Apart G b b a) :
    cost V G w a + cost V G w b ≤ cost V G w s := by
  let v := ![cost V G w a,cost V G w b]
  have e : (independent (Fin 2)).price V v = cost V G w a + cost V G w b := by
    rw [independent_price,Fin.sum_univ_two]
    · rfl
    · intro i; fin_cases i <;> apply cost_nonneg
  rw [← e]
  refine quotient V G w _ s ![a,b] v hw (by intro i; fin_cases i <;> assumption) ?_
    (by intro i; fin_cases i <;> exact le_rfl)
  intro i j k x y z hx hy hz p
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact ⟨rfl,rfl⟩
  · exact (l hx hy hz p).elim
  · exact (l hz hx hy (h.rot (h.rot p))).elim
  · exact (r hy hz hx (h.rot p)).elim
  · exact (l hy hz hx (h.rot p)).elim
  · exact (r hz hx hy (h.rot (h.rot p))).elim
  · exact (r hx hy hz p).elim
  · exact ⟨rfl,rfl⟩

lemma ordered_cost (V : Global T) (hw : ∀ i, 0 ≤ w i) (ha : a ⊆ s) (hb : b ⊆ s)
    (h : Symm G) (r : Apart G b b a) :
    S V (cost V G w a) (cost V G w b) ≤ cost V G w s := by
  refine quotient V G w ordered s ![a,b] _ hw (by intro i; fin_cases i <;> assumption)
    ?_ (by intro i; fin_cases i <;> exact le_rfl)
  intro i j k x y z hx hy hz p
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals change S2 _ _ _; try unfold S2; decide
  · exact (r hy hz hx (h.rot p)).elim
  · exact (r hz hx hy (h.rot (h.rot p))).elim
  · exact (r hx hy hz p).elim

def times (G : Model ι) (H : Model κ) : Model (ι × κ) :=
  ⟨fun i j k => G.H i.1 j.1 k.1 ∧ H.H i.2 j.2 k.2,fun _ => ⟨G.diag _,H.diag _⟩⟩

def tensor (w : ι → ℝ) (v : κ → ℝ) (x : ι × κ) := w x.1 * v x.2

lemma cost_times (V : Global T) (G : Model ι) (H : Model κ)
    {v : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (s : Finset ι) (u : Finset κ) :
    cost V (times G H) (tensor w v) (s ×ˢ u) = cost V G w s * cost V H v u := by
  by_cases hx : ∃ i : s, 0 < w i
  swap
  · push Not at hx
    have eq (i : s) : w i = 0 := le_antisymm (hx i) (hw i)
    simp only [cost,Model.price, show ¬(∃ i : s, 0 < w i) by simp [eq],dite_false,zero_mul]
    rw [dite_eq_right]
    rintro ⟨i,hi⟩
    have e : w i.val.1 = 0 := eq ⟨_,(Finset.mem_product.mp i.property).1⟩
    simp [tensor,e] at hi
  by_cases hy : ∃ j : u, 0 < v j
  swap
  · push Not at hy
    have eq (i : u) : v i = 0 := le_antisymm (hy i) (hv i)
    simp only [cost,Model.price, show ¬(∃ i : u, 0 < v i) by simp [eq],dite_false,mul_zero]
    rw [dite_eq_right]
    rintro ⟨i,hi⟩
    have e : v i.val.2 = 0 := eq ⟨_,(Finset.mem_product.mp i.property).2⟩
    simp [tensor,e] at hi
  have hz : ∃ i : s ×ˢ u, 0 < tensor w v i := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ⟨⟨(i,j),Finset.mem_product.mpr ⟨i.property,j.property⟩⟩,mul_pos hi hj⟩
  let X := (block G s).graph (fun i => w i) hx
  let Y := (block H u).graph (fun j => v j) hy
  rw [cost,cost,cost,(block _ _).eq V hz,(block _ _).eq V hx,(block _ _).eq V hy,
    ← V.multiply X Y (Signed.product X Y) rfl]
  refine le_antisymm (V.transport _ _ ⟨fun i =>
      (⟨i.val.1,(Finset.mem_product.mp i.property).1⟩,
       ⟨i.val.2,(Finset.mem_product.mp i.property).2⟩),fun _ _ _ p => p,?_⟩)
    (V.transport _ _ ⟨fun i => ⟨(i.1.val,i.2.val),Finset.mem_product.mpr
      ⟨i.1.property,i.2.property⟩⟩,fun _ _ _ p => p,?_⟩)
  · exact fun i => (Real.toNNReal_mul (hw i.val.1)).symm
  · exact fun i => Real.toNNReal_mul (hw i.1.val)

lemma singleton_cost (V : Global T) (G : Model ι) (hw : ∀ i, 0 ≤ w i) (i : ι) :
    cost V G w {i} = w i := by
  refine le_antisymm (((block G {i}).upper V (w := fun j => w j.val)
    (fun _ => hw _)).trans ?_) ((block G {i}).lower V (fun j => w j.val) ⟨i,by simp⟩)
  rw [Finset.sum_coe_sort]
  simp

lemma line (s : Axial.Contact V) {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.p / s.x * x + (1-s.p) / s.y * y ≤ S V x y := by
  rcases hy.eq_or_lt with e|e
  · rw [← e,mul_zero,add_zero]
    exact (mul_le_of_le_one_left hx ((div_le_one s.xp).mpr s.px)).trans
      (ordered.lower V ![x,0] 0)
  · exact s.line hx e

lemma transfer (t : Axial.Contact V) (hw : ∀ i, 0 ≤ w i)
    (ha : a ⊆ s) (hb : b ⊆ s) (hc : c ⊆ b)
    (h : Symm G) (l : Apart G a a b) (r : Apart G a b c) :
    (1-t.p) / t.y * cost V G w a + t.p * cost V G w b +
      (1-t.p) * cost V G w c ≤ cost V G w s := by
  let H := times G ordered
  let u := ![t.x,t.y]
  let v := tensor w u
  have hu (i) : 0 ≤ u i := by fin_cases i; exact t.xp.le; exact t.yp.le
  have hv (i) : 0 ≤ v i := mul_nonneg (hw _) (hu _)
  have hs : Symm H := by
    exact ⟨fun e => ⟨h.rot e.1,(show ∀ i j k, S2 i j k → S2 j k i by unfold S2; decide) _ _ _ e.2⟩,
      fun e => ⟨h.swap e.1,(show ∀ i j k, S2 i j k → S2 j i k by unfold S2; decide) _ _ _ e.2⟩⟩
  let A := a ×ˢ (Finset.univ : Finset (Fin 2))
  let B := b ×ˢ ({0} : Finset (Fin 2))
  let C := c ×ˢ ({1} : Finset (Fin 2))
  let U := s ×ˢ (Finset.univ : Finset (Fin 2))
  have p : cost V H v A + cost V H v C ≤ cost V H v (A ∪ C) := by
    apply sum_cost V hv Finset.subset_union_left Finset.subset_union_right hs
    · intro i j k hi hj hk e
      exact l (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hj).1
        (hc (Finset.mem_product.mp hk).1) e.1
    · intro i j k hi hj hk e
      exact r (Finset.mem_product.mp hk).1 (hc (Finset.mem_product.mp hi).1)
        (Finset.mem_product.mp hj).1 (h.rot (h.rot e.1))
  have z : S V (cost V H v B) (cost V H v (A ∪ C)) ≤ cost V H v U := by
    refine ordered_cost V hv (Finset.product_subset_product hb (Finset.subset_univ _))
      (Finset.union_subset (Finset.product_subset_product ha (by exact le_rfl))
        (Finset.product_subset_product (hc.trans hb) (Finset.subset_univ _))) hs ?_
    intro i j k hi hj hk e
    have kb := (Finset.mem_product.mp hk).1
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · exact l (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hj).1 kb e.1
    · exact r (Finset.mem_product.mp hi).1 kb (Finset.mem_product.mp hj).1 (h.rot (h.swap e.1))
    · exact r (Finset.mem_product.mp hj).1 kb (Finset.mem_product.mp hi).1 (h.rot e.1)
    · have bad := e.2
      rw [Finset.mem_singleton.mp (Finset.mem_product.mp hi).2,
        Finset.mem_singleton.mp (Finset.mem_product.mp hj).2,
        Finset.mem_singleton.mp (Finset.mem_product.mp hk).2] at bad
      exact bad rfl
  have m := (add_le_add le_rfl (mul_le_mul_of_nonneg_left p
    (div_nonneg t.other.le t.yp.le))).trans
    ((line t (cost_nonneg V H v B) (cost_nonneg V H v (A ∪ C))).trans z)
  have val : cost V ordered u Finset.univ = 1 := (cost_univ _ _ _).trans t.unit
  simp only [A,B,C,U,H,v,cost_times V G ordered hw hu,val,mul_one,singleton_cost V ordered hu] at m
  change t.p / t.x * (_ * t.x) + (1-t.p) / t.y * (_ + _ * t.y) ≤ _ at m
  exact le_trans (le_of_eq (by have := t.xp; have := t.yp; field_simp; ring)) m

end Shannon.Layer
