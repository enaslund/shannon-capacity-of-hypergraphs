module

public import Shannon.LayerQuotient

@[expose] public section

/-!
# A uniform bound for binary point labels

A random linear form splits a point graph into a free part and another
point graph. Summing the quotient estimates before passing to the
supremum gives one fraction that works for all weighted point graphs.
-/

noncomputable section
namespace Shannon.Layer
open Tensor Target Flags
open scoped Classical
attribute [scoped instance] Shannon.Flags.wordModule
set_option backward.isDefEq.respectTransparency false

variable (V : Global cap)

/-- Combine bounds for all outcomes of a finite experiment. -/
theorem price_sum {γ δ : Type} [Fintype δ] [Nonempty δ]
    (M : Model δ) (s : Finset γ) (w : γ → δ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    M.price V (fun j => ∑ i ∈ s, w i j) ≤ ∑ i ∈ s, M.price V (w i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using M.upper V (w := fun _ => 0) (fun _ => le_rfl)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (M.combine V (hw i) (fun j => Finset.sum_nonneg fun i _ => hw i j)
      (fun _ => le_rfl)).trans (add_le_add le_rfl ih)

variable {β ι : Type} [Fintype β] [Fintype ι]

lemma free (G : Model β) (w : β → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ∀ i j k, G.H i j k → i = j ∧ j = k) : ∑ i, w i ≤ G.price V w := by
  have h : G = independent β := by
    have hr : G.H = (independent β).H := by
      ext i j k
      exact ⟨e i j k,by rintro ⟨rfl,rfl⟩; exact G.diag _⟩
    cases G
    simp_all only [independent]
  rw [h,independent_price _ _ hw]

/-- A proper triple carries a zero sum of nonzero binary vectors. -/
def PointBound (q : ℝ) : Prop :=
  ∀ {β ι : Type} [Fintype β] [Fintype ι] (G : Model β) (w : β → ℝ) (L : β → ι → F),
    (∀ i, 0 ≤ w i) → (∀ i, L i ≠ 0) →
    (∀ i j k, G.H i j k → (i = j ∧ j = k) ∨ L i + L j + L k = 0) →
    q * ∑ i, w i ≤ G.price V w

scoped instance maps (E D : Type) [AddCommGroup E] [Module F E] [Finite E]
    [AddCommGroup D] [Module F D] [Finite D] : Fintype (E →ₗ[F] D) := by
  letI : Fintype E := Fintype.ofFinite E
  letI : Fintype D := Fintype.ofFinite D
  exact Fintype.ofInjective (fun f : E →ₗ[F] D => (f : E → D)) DFunLike.coe_injective

private abbrev Form (ι : Type) := (ι → F) →ₗ[F] F

private def side (x : F) : Fin 2 := if x = 0 then 1 else 0

private lemma balanced {x : ι → F} (hx : x ≠ 0) (b : Fin 2) (w : ℝ) :
    (∑ f : Form ι, if side (f x) = b then w else 0) =
      (Fintype.card (Form ι) : ℝ) / 2 * w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hx' : x i = 1 := ((show ∀ t : F, t = 0 ∨ t = 1 by decide) _).resolve_left hi
  let g : Form ι := LinearMap.proj i
  have hg : g x = 1 := hx'
  let h (f : Form ι) := if side (f x) = b then w else 0
  have e : (∑ f, h f) = ∑ f, h (f+g) :=
    (Fintype.sum_equiv (Equiv.addRight g) _ _ (fun _ => rfl)).symm
  have d : ∑ f, (h f + h (f+g)) = (Fintype.card (Form ι) : ℝ) * w := by
    rw [← show (∑ _ : Form ι, w) = (Fintype.card (Form ι) : ℝ) * w by simp]
    apply Finset.sum_congr rfl
    intro f _
    have he : (1 : F) + 1 = 0 := by decide
    rcases (show ∀ t : F, t = 0 ∨ t = 1 by decide) (f x) with hfx | hfx <;>
      fin_cases b <;> simp [h,side,hg,hfx,he]
  rw [Finset.sum_add_distrib, ← e] at d
  change (∑ f, h f) = _
  linarith

private def split (L : β → ι → F) (f : Form ι) (b : Fin 2) :=
  Finset.univ.filter (fun i => side (f (L i)) = b)

private lemma average (L : β → ι → F) (hL : ∀ i, L i ≠ 0) (w : β → ℝ) (b : Fin 2) :
    (∑ f : Form ι, ∑ i : split L f b, w i.val) =
      (Fintype.card (Form ι) : ℝ) / 2 * ∑ i, w i := by
  simp only [Finset.sum_coe_sort]
  simp only [split,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => balanced (hL i) _ _

private lemma parity (x y z : F) (h : x = y ∧ y = z ∨ x + y + z = 0) :
    S2 (side x) (side y) (side z) ∧
      (side x = 0 → side y = 0 → side z = 0 → x + y + z ≠ 0) := by
  revert h x y z
  unfold side S2
  decide

private lemma point_step {q : ℝ} (hq : PointBound V q) (hq₀ : 0 ≤ q) :
    PointBound V (S V 1 q / 2) := by
  intro β ι _ _ G w L hw hL h
  let p : Fin 2 → ℝ := ![1,q]
  let W (f : Form ι) (b : Fin 2) := p b * ∑ i : split L f b, w i.val
  have hw' (f : Form ι) (b : Fin 2) : 0 ≤ W f b := by
    refine mul_nonneg ?_ (Finset.sum_nonneg fun i _ => hw i.val)
    fin_cases b
    · exact zero_le_one
    · exact hq₀
  have one (f : Form ι) : ordered.price V (W f) ≤ G.price V w := by
    rw [← cost_univ V G w]
    refine quotient V G w ordered _ (split L f) _ hw
      (fun _ => Finset.subset_univ _) ?_ ?_
    · intro a b c i j k hi hj hk hijk
      rw [← (Finset.mem_filter.mp hi).2, ← (Finset.mem_filter.mp hj).2,
        ← (Finset.mem_filter.mp hk).2]
      apply (parity _ _ _ _).1
      rcases h i j k hijk with ⟨rfl,rfl⟩ | hs
      · exact Or.inl ⟨rfl,rfl⟩
      · right
        rw [← map_add,← map_add,hs,map_zero]
    · intro b
      fin_cases b
      · change 1 * _ ≤ _
        rw [one_mul]
        apply free V (block G _) (fun i => w i.val) (fun _ => hw _)
        intro i j k he
        rcases h _ _ _ he with hd | hs
        · exact ⟨Subtype.ext hd.1, Subtype.ext hd.2⟩
        · have he' : f (L i.val) + f (L j.val) + f (L k.val) = 0 := by
            rw [← map_add, ← map_add,hs,map_zero]
          exact ((parity _ _ _ (.inr he')).2 (Finset.mem_filter.mp i.property).2
            (Finset.mem_filter.mp j.property).2 (Finset.mem_filter.mp k.property).2 he').elim
      · apply hq (block G _) (fun i => w i.val) (fun i => L i.val)
          (fun _ => hw _) (fun _ => hL _)
        intro i j k he
        exact (h i.val j.val k.val he).imp_left fun ⟨a,b⟩ => ⟨Subtype.ext a,Subtype.ext b⟩
  have total := (price_sum V ordered Finset.univ W hw').trans
    (Finset.sum_le_sum fun f _ => one f)
  let n := (Fintype.card (Form ι) : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hs : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw _)
  have t : (fun b => ∑ f, W f b) = (fun b => (n/2 * ∑ i, w i) * p b) := by
    funext b
    unfold W
    rw [← Finset.mul_sum,average L hL,mul_comm]
  rw [t,ordered.scale V p (by positivity),Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at total
  apply le_of_mul_le_mul_left _ hn
  unfold S
  change n * (ordered.price V p / 2 * ∑ i, w i) ≤ _
  change n / 2 * _ * _ ≤ n * _ at total
  linarith only [total]

/-- Closure of an admissible set of fractions under its finite supremum. -/
lemma sup_fraction (s : Set ℝ) (hs : s.Nonempty) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ r ∈ s, r*x ≤ y) : sSup s * x ≤ y := by
  rcases hx.eq_or_lt with e | hx
  · rwa [← e,mul_zero]
  exact (le_div_iff₀ hx).mp (csSup_le hs (fun r hr => (le_div_iff₀ hx).mpr (h r hr)))

theorem point_max :
    ∃ q, 1/2 ≤ q ∧ q ≤ 1 ∧ S V 1 q ≤ 2*q ∧ ∀ q' ≤ q, PointBound V q' := by
  let s := {q | PointBound V q ∧ q ≤ 1}
  have hz : (0:ℝ) ∈ s := by
    refine ⟨?_,zero_le_one⟩
    intro β ι _ _ G w _ _ _ _
    rw [zero_mul]
    exact G.nonneg V w
  have hne : s.Nonempty := ⟨0,hz⟩
  have hu : ∀ x ∈ s, x ≤ (1:ℝ) := fun _ hx => hx.2
  have hb : BddAbove s := ⟨1,fun {x} => hu x⟩
  let q := sSup s
  have hq₀ : 0 ≤ q := le_csSup hb hz
  have hq₁ : q ≤ 1 := csSup_le hne hu
  have hq (x : ℝ) (hx : x ≤ q) : PointBound V x := by
    intro β ι _ _ G w L hw hL h
    have hn : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
    exact (mul_le_mul_of_nonneg_right hx hn).trans
      (sup_fraction s hne _ _ hn (G.nonneg V w) (fun _ hr => hr.1 G w L hw hL h))
  have hw : ∀ i : Fin 2, 0 ≤ ![1,q] i := by
    intro i
    fin_cases i
    · exact zero_le_one
    · exact hq₀
  have hu' : S V 1 q / 2 ≤ 1 := by
    have e := ordered.upper V hw
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at e
    unfold S
    linarith
  have hs : S V 1 q ≤ 2*q := by
    have u : S V 1 q / 2 ≤ q := le_csSup hb ⟨point_step V (hq q le_rfl) hq₀,hu'⟩
    linarith
  have h₁ : 1 ≤ S V 1 q := ordered.lower V ![1,q] 0
  exact ⟨q,by linarith,hq₁,hs,hq⟩

theorem point (sun : 1.5833 ≤ capacity S2) :
    ∃ q, 0.5833 ≤ q ∧ q ≤ 1 ∧ S V 1 q ≤ 2*q ∧ ∀ q' ≤ q, PointBound V q' := by
  obtain ⟨q,hlo,hq₁,hs,hq⟩ := point_max V
  refine ⟨q,?_,hq₁,hs,hq⟩
  have hw : ∀ i : Fin 2, 0 ≤ ![1,q] i := by
    intro i
    fin_cases i
    · exact zero_le_one
    · exact le_trans (by norm_num) hlo
  have hd : ∀ i : Fin 2, 0 ≤ ![0,1-q] i := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact sub_nonneg.mpr hq₁
  have e := ordered.combine V (w := ![1,1]) hw hd (by intro i; fin_cases i <;> simp)
  have t := ordered.upper V hd
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at t
  have l := sun.trans (Binary.dominate V)
  rw [← section_one] at l
  unfold S at hs l
  linarith

end Shannon.Layer
