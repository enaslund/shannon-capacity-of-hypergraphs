module

public import TorusNote.Deletion

@[expose] public section

/-!
## From approximate to genuine progressions

On the retained set, a triple whose character coordinates almost form
a progression gives a genuine progression with nearby first two entries.
This finite statement replaces the use of the Kronecker factor in the note.
-/

noncomputable section
namespace TorusNote.Model
open Finset Filter
open scoped BigOperators Classical

variable {D : Model} {f g v : D.Signal} {t p : ℝ}

private lemma product_error {a b c x y z : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    a*b*c - x*y*z ≤ |a-x|+|b-y|+|c-z| := by
  have bound {a x b c : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
      (a-x)*b*c ≤ |a-x| := by
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hb.1 hc.1)).trans
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left hc.1 hb.2).trans hc.2)
  linarith [bound (a := a) (x := x) hb hc,bound (a := b) (x := y) hx hc,
    bound (a := c) (x := z) hx hy]

namespace Kernel
variable (W : Kernel D) {i : ℕ} {x y z : D.G i}

lemma compare (hg : UnitRange g) (hv : UnitRange v) (x y : D.G i) :
    W.count g i x y - W.count v i x y ≤ W.first (gap g v) i x +
      W.first (gap g v) i y + W.last (gap g v) i (2*y-x) := by
  unfold count last
  rw [← W.pair_sub, ← W.pair_first,← W.pair_second,← W.pair_add,← W.pair_add]
  exact W.pair_mono (fun _ _ _ _ => product_error
    (hg i _) (hg i _) (hv i _) (hv i _))

lemma coarse (ht : 0 < t) (hx : 2*t < g i x) (hy : 2*t < g i y)
    (hz : 2*t < g i z) (hw : |g i (2*y-x) - g i z| < t/4)
    (hu : ∀ u, 0 < W.K i u → ∀ a, |g i (a+u)-g i a| < t/4) :
    t^3 ≤ W.count g i x y := by
  apply le_trans (W.pair_const i (t^3)).symm.le
  apply W.pair_mono
  intro a b ha hb
  let w := 2*y-x
  have h₁ : t ≤ g i (x+a) := by linarith [(abs_lt.mp (hu a ha x)).1]
  have h₂ : t ≤ g i (y+b) := by linarith [(abs_lt.mp (hu b hb y)).1]
  have h₃ : t ≤ g i (w+2*b-a) := by
    have hw' : 2*t-t/4 < g i w := by unfold w; linarith [(abs_lt.mp hw).1]
    have h' := (abs_lt.mp (hu a ha (w+b+b-a))).2
    rw [sub_add_cancel] at h'
    rw [two_mul,← add_assoc]
    linarith [(abs_lt.mp (hu b hb w)).1,(abs_lt.mp (hu b hb (w+b))).1]
  rw [pow_succ,sq]
  exact mul_le_mul (mul_le_mul h₁ h₂ ht.le (ht.le.trans h₁)) h₃ ht.le
    (mul_nonneg (ht.le.trans h₁) (ht.le.trans h₂))

lemma positive (hg : UnitRange g) (hv : UnitRange v) (ht : 0 < t) (hp : p = t^3/8)
    (hx : W.Good f g v t p i x) (hy : W.Good f g v t p i y) (hz : W.Good f g v t p i z)
    (hw : |g i (2*y-x) - g i z| < t/4)
    (hu : ∀ u, 0 < W.K i u → ∀ a, |g i (a+u)-g i a| < t/4)
    (hl : |W.last (gap g v) i (2*y-x)-W.last (gap g v) i z| < p)
    (hc : |W.count f i x y - W.count v i x y| ≤ p) :
    0 < W.count f i x y := by
  have h1 := W.coarse ht hx.2.1 hy.2.1 hz.2.1 hw hu
  have h2 := W.compare hg hv x y
  linarith [hx.2.2.1,hy.2.2.1,hz.2.2.2,(abs_lt.mp hl).2,(abs_le.mp hc).1,pow_pos ht 3]

end Kernel

structure Core (f : D.Signal) (E : Finset D.Freq) (r ζ : ℝ) (s : Finset D.Freq)
    (ρ : ℝ) (i : ℕ) (V : Finset (D.G i)) : Prop where
  mass : (𝔼 x, f i x) ≤ (V.card:ℝ)/D.size i + ζ
  inside : ∀ x ∈ V, 0 < f i x
  realize : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, Near s ρ (2*y-x-z) →
    ∃ a b, Near E r a ∧ Near E r b ∧
      0 < f i (x+a) ∧ 0 < f i (y+b) ∧ 0 < f i ((2*y-x)+2*b-a)

/-- An arbitrary finite list E of distinguished frequencies can be retained.
The new list s and its tolerance ρ are fixed before choosing the index i. -/
theorem regular_subset (vf : UnitRange f) (E : Finset D.Freq)
    {r ζ : ℝ} (hr : 0 < r) (hζ : 0 < ζ) :
    ∃ (s : Finset D.Freq) (ρ : ℝ), E ⊆ s ∧ 0 < ρ ∧
      ∀ᶠ i in (along : Filter ℕ), ∃ V, Core f E r ζ s ρ i V := by
  let t := ζ/12
  let p := t^3/8
  let e := min t ((p*t)^2/2)
  have ht : 0 < t := by unfold t; positivity
  have hp : 0 < p := by unfold p; positivity
  have he : 0 < e := lt_min ht (by positivity)
  obtain ⟨g,ag⟩ := approximate vf he
  obtain ⟨B,b,hb,hg⟩ := ag.reg (t/4) (by positivity)
  obtain ⟨W,hs⟩ := kernel (B∪E) (lt_min hb hr)
  have hM := zero_lt_one.trans_le W.one_le
  let u := min e (p/(18*W.M^3))
  have hu : 0 < u := lt_min he (by positivity)
  have hcu : 18*W.M^3*u ≤ p := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hdel : e+u ≤ (p*t)^2 := by
    have h₁ : u ≤ e := min_le_left _ _
    have h₂ : e ≤ (p*t)^2/2 := min_le_right _ _
    linarith
  obtain ⟨v,av⟩ := approximate vf hu
  obtain ⟨L,l,hl,hL⟩ := W.last_regular (gap_bound ag.values av.values) p hp
  refine ⟨(B∪E)∪L,min b l,subset_union_right.trans subset_union_left,lt_min hb hl,?_⟩
  filter_upwards [W.kept_mass vf ag av ht hp (min_le_left _ _) hdel,
    W.count_change vf av hu] with i hm hc
  have hnear {x : D.G i} (hx : 0 < W.K i x) : Near E r x :=
    (hs i x hx).mono subset_union_right (min_le_right ..)
  refine ⟨W.kept f g v t p i,⟨by rwa [show 12*t = ζ by unfold t; ring] at hm,
    fun x hx => (W.mem_kept.mp hx).1,?_⟩⟩
  intro x hx y hy z hz hw
  have h₁ := hg i (2*y-x) z (hw.mono
    (subset_union_left.trans subset_union_left) (min_le_left ..))
  have h₂ := hL i (2*y-x) z (hw.mono subset_union_right (min_le_right ..))
  have h₃ (a : D.G i) (ha : 0 < W.K i a) (w : D.G i) : |g i (w+a)-g i w| < t/4 :=
    hg i _ _ (by
      rw [add_sub_cancel_left]
      exact (hs i a ha).mono subset_union_left (min_le_left ..))
  have hpos := W.positive ag.values av.values ht (show p = t^3/8 from rfl)
    (W.mem_kept.mp hx) (W.mem_kept.mp hy) (W.mem_kept.mp hz)
    h₁ h₃ h₂ ((hc x y).trans hcu)
  obtain ⟨a,b,ha,hb,h⟩ := W.witness vf hpos
  exact ⟨a,b,hnear ha,hnear hb,h⟩

end TorusNote.Model
