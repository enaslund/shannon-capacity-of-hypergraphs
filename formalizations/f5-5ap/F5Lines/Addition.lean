module

public import F5Lines.Products

/-!
# Separated alphabets

Let c be the largest uniform constant such that two separated parts of
prices x, y give a lower bound c(x+y). Certainly c ≥ 1/2. Split the square
according as the two parts agree or disagree. The off-diagonal contains
two identical copies of the same product, so it contributes 2xy without
a loss. This improves c unless c = 1.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset
variable {ι : Type} {G H K : Box}

def Box.pull (G : Box) [Fintype ι] (f : ι → G.A) : Box where
  A := ι
  rel x := G.rel fun t => f (x t)
  diag _ := G.diag _
  wt x := G.wt (f x)
  nn _ := G.nn _

def Box.includeMap (G : Box) [Fintype ι] (f : ι → G.A) : Map (G.pull f) G :=
  ⟨f, fun _ => id, fun _ => le_rfl⟩

open Classical in
def Box.sub (G : Box) (p : G.A → Prop) := G.pull (Subtype.val : Subtype p → G.A)

/-- The two images have distinct labels, constant throughout each reading. -/
structure Cut (G H K : Box) where
  f : Map G K
  g : Map H K
  bit : K.A → Bool
  same : ∀ x, K.rel x → Flat (fun t => bit (x t))
  left : ∀ x, bit (f.f x) = true
  right : ∀ x, bit (g.f x) = false

namespace Cut
variable (D : Cut G H K)

def even (D : Cut G H K) := (K ⊗₅ K).sub fun x => D.bit x.1 = D.bit x.2

def odd (D : Cut G H K) := (K ⊗₅ K).sub fun x => D.bit x.1 ≠ D.bit x.2

def square : Cut D.even D.odd (K ⊗₅ K) where
  f := ⟨Subtype.val, fun _ => id, fun _ => le_rfl⟩
  g := ⟨Subtype.val, fun _ => id, fun _ => le_rfl⟩
  bit x := D.bit x.1 == D.bit x.2
  same _ h t u := congrArg₂ (fun a b : Bool => a == b) (D.same _ h.1 t u) (D.same _ h.2 t u)
  left x := beq_iff_eq.mpr x.property
  right x := beq_eq_false_iff_ne.mpr x.property

def diagonal : Cut (G ⊗₅ G) (H ⊗₅ H) D.even where
  f := ⟨fun x => ⟨(D.f.f x.1, D.f.f x.2), (D.left _).trans (D.left _).symm⟩,
    (D.f.prod D.f).proj, (D.f.prod D.f).le⟩
  g := ⟨fun x => ⟨(D.g.f x.1, D.g.f x.2), (D.right _).trans (D.right _).symm⟩,
    (D.g.prod D.g).proj, (D.g.prod D.g).le⟩
  bit x := D.bit x.val.1
  same _ h := D.same _ h.1
  left _ := D.left _
  right _ := D.right _

abbrev two : Box := ⟨Bool, Flat, fun _ _ _ => rfl, fun _ => 1, fun _ => zero_le_one⟩

def cross : Map (two ⊗₅ G ⊗₅ H) D.odd where
  f x := if x.1 = true then
    ⟨(D.f.f x.2.1, D.g.f x.2.2), by simp [D.left, D.right]⟩
    else ⟨(D.g.f x.2.2, D.f.f x.2.1), by simp [D.left, D.right]⟩
  proj x h := by
    simp only [two, odd, Box.sub, pull, tensor] at x h ⊢
    have hx : Flat (fun t => (x t).1) := by
      have hi := D.same _ h.1
      simpa [apply_ite, D.left, D.right, two, tensor] using hi
    refine ⟨hx, ?_⟩
    by_cases e : (x 0).1 = true
    · have ht (t) := (hx t 0).trans e
      simp only [ht, ite_true] at h
      exact ⟨D.f.proj _ h.1, D.g.proj _ h.2⟩
    · have ht (t) := (hx t 0).trans (Bool.eq_false_iff.mpr e)
      simp only [ht, Bool.false_eq_true, ite_false] at h
      exact ⟨D.f.proj _ h.2, D.g.proj _ h.1⟩
  le x := by
    have h := (D.f.prod D.g).le x.2
    by_cases he : x.1 = true
    · simpa [he, odd, Box.sub, pull, two, tensor, Map.prod] using h
    · simp only [he, two, tensor, one_mul, odd, Box.sub, pull]
      rw [mul_comm (K.wt _)]
      exact h
end Cut

namespace Price
variable (V : Price)

private def factors (V : Price) : Set ℝ :=
  {c | c ≤ 1 ∧ ∀ G H K, Cut G H K → c * (V.v G + V.v H) ≤ V.v K}

private theorem improve {c : ℝ} (hc : 0 < c) (hc' : c < 1) (hcV : c ∈ V.factors) :
    ∃ d ∈ V.factors, c < d := by
  let t := (1-c)/2
  have ht : 0 < t := by unfold t; linarith
  let d := min (1-t) (√(c^2 + 2*c*(1-c)*t^2))
  have hd : c < d := lt_min (by unfold t; linarith)
    (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by have := sub_pos.mpr hc'; positivity)))
  refine ⟨d, ⟨(min_le_left ..).trans (by linarith), ?_⟩, hd⟩
  intro G H K D
  let x := V.v G
  let y := V.v H
  let z := V.v K
  have hx : 0 ≤ x := V.nn _
  have hy : 0 ≤ y := V.nn _
  have hz : 0 ≤ z := V.nn _
  by_cases hl : (1-t)*(x+y) ≤ z
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (add_nonneg hx hy)).trans hl
  have hxy : (t*(x+y))^2 ≤ x*y := by
    rw [sq]
    apply mul_le_mul _ _ (mul_nonneg ht.le (add_nonneg hx hy)) hx
    · have : y ≤ z := V.mono D.g
      linarith
    · have : x ≤ z := V.mono D.f
      linarith
  have h₁ : c*(x^2+y^2) ≤ V.v D.even := by
    simpa only [prod, sq] using hcV.2 _ _ _ D.diagonal
  have h₂ : 2*(x*y) ≤ V.v D.odd := by
    have htwo : 2 ≤ V.v Cut.two := by
      have h : Cut.two.Indep (fun x : Bool => x) := fun _ hi => hi
      simpa [Cut.two, Fintype.sum_bool, one_add_one_eq_two] using V.code h
    have h := V.mono D.cross
    rw [prod, prod] at h
    exact (mul_le_mul_of_nonneg_right htwo (mul_nonneg hx hy)).trans h
  have h₃ : c*(c*(x^2+y^2)+2*(x*y)) ≤ z^2 := by
    have h := hcV.2 _ _ _ D.square
    rw [prod, ← sq] at h
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le).trans h
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hz
  change (d*(x+y))^2 ≤ _
  rw [mul_pow]
  have hd' : d^2 ≤ c^2 + 2*c*(1-c)*t^2 := by
    have := sub_pos.mpr hc'
    exact (pow_le_pow_left₀ (hc.trans hd).le (min_le_right ..) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  apply (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans
  apply le_trans _ h₃
  have h := mul_le_mul_of_nonneg_left hxy (show 0 ≤ 2*c*(1-c) by
    have := sub_pos.mpr hc'; positivity)
  linarith

theorem add (D : Cut G H K) : V.v G + V.v H ≤ V.v K := by
  have half : (1/2 : ℝ) ∈ V.factors :=
    ⟨by norm_num, fun _ _ _ D => by linarith [V.mono D.f, V.mono D.g]⟩
  let c := sSup V.factors
  have hb : BddAbove V.factors := ⟨1, fun _ h => h.1⟩
  have he : V.factors.Nonempty := ⟨_, half⟩
  have hc : c ∈ V.factors := by
    refine ⟨csSup_le he (fun _ h => h.1), fun X Y Z E => ?_⟩
    rcases (add_nonneg (V.nn X) (V.nn Y)).eq_or_lt with h|h
    · rw [← h, mul_zero]; exact V.nn Z
    · exact (le_div_iff₀ h).mp
        (csSup_le he (fun _ hf => (le_div_iff₀ h).mpr (hf.2 _ _ _ E)))
  have hc' : c = 1 := by
    by_contra h
    obtain ⟨d, hd, h'⟩ := V.improve (lt_of_lt_of_le (by norm_num) (le_csSup hb half))
      (hc.1.lt_of_ne h) hc
    exact h'.not_ge (le_csSup hb hd)
  simpa only [hc', one_mul] using hc.2 _ _ _ D

end Price
end Shannon.Lines
