module

public import F5Lines.Basic

/-!
# Simultaneous upper bounds

A price list is consistent if it is closed under products and every price
bounds every independent weight. Start with powers of the target and take a
maximal consistent list. Adding a proposed price for X would add precisely
the tests on Xⁿ times a previously priced factor. This gives an optimality
principle for the least price in the list.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset

variable {G H : Box} {a b : ℝ}

/-- Fix the first letter of a code in a product. -/
theorem Box.Fits.slice (h : H.Fits b) (G : Box) :
    (G ⊗₅ H).Fits ((∑ i, G.wt i) * b) := by
  classical
  intro ι _ w hw
  rw [← Fintype.sum_fiberwise (fun i => (w i).1), sum_mul]
  refine sum_le_sum fun x _ => ?_
  let I := {i // (w i).1 = x}
  have hx : H.Indep (fun i : I => (w i.val).2) := by
    intro i hi t u
    apply Subtype.ext
    apply hw (fun j => (i j).val) _ t u
    exact ⟨by simp only [(i _).property]; exact G.diag x, hi⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h I _ hx) (G.nn x))
  rw [mul_sum]
  exact sum_le_sum fun i _ => by change G.wt _ * _ ≤ _; rw [i.property]

theorem Box.total_power (G : Box) (n : ℕ) :
    ∑ i, (G.power n).wt i = (∑ i, G.wt i) ^ n := by
  classical
  change ∑ x : Fin n → G.A, ∏ j, G.wt (x j) = _
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => G.wt x)]
  simp

/-- In addition to the product upper bound, prices satisfy a converse
test against every auxiliary alphabet. -/
structure Price where
  v : Box → ℝ
  fits (G : Box) : G.Fits (v G)
  upper (G H : Box) : v (G ⊗₅ H) ≤ v G * v H
  optimal (G : Box) (a : ℝ) : 0 ≤ a →
    (∀ (n : ℕ) (H : Box), (G.power n ⊗₅ H).Fits (a ^ n * v H)) → v G ≤ a

namespace Price

private abbrev Ledger := Set (Box × ℝ)

private structure Valid (S : Ledger) : Prop where
  fits : ∀ {G r}, (G, r) ∈ S → G.Fits r
  prod : ∀ {G H a b}, (G, a) ∈ S → (H, b) ∈ S → (G ⊗₅ H, a*b) ∈ S

private theorem extend (S : Ledger) (hs : Maximal Valid S)
    (he : (one, 1) ∈ S) (G : Box) (_ha : 0 ≤ a)
    (h : ∀ n H b, (H, b) ∈ S → (G.power n ⊗₅ H).Fits (a^n * b)) :
    (G, a) ∈ S := by
  let T : Ledger := {p | ∃ n H b, (H, b) ∈ S ∧
    Nonempty (Map p.1 (G.power n ⊗₅ H)) ∧ p.2 = a^n * b}
  have hv : Valid T := by
    constructor
    · rintro X r ⟨n, H, b, hb, ⟨f⟩, hr⟩
      change r = _ at hr
      exact hr.symm ▸ f.fits (h n H b hb)
    · rintro X Y r s ⟨n, H, b, hb, ⟨f⟩, hr⟩ ⟨m, K, c, hc, ⟨g⟩, hs'⟩
      refine ⟨n+m, _, _, hs.prop.prod hb hc, ⟨((f.prod g).trans
        (Map.braid _ _ _ _)).trans ((Map.join G n m).prod (.refl _))⟩, ?_⟩
      change r*s = _
      change r = _ at hr
      change s = _ at hs'
      rw [hr, hs', pow_add, mul_mul_mul_comm]
  have sub : S ⊆ T := by
    rintro ⟨X, x⟩ hx
    refine ⟨0, X, x, hx, ⟨⟨fun y => (Fin.elim0, y), fun _ h => h.2, ?_⟩⟩, by simp⟩
    intro y
    simp [tensor, power, Box.pi]
  apply hs.le_of_ge hv sub
  refine ⟨1, one, 1, he, ⟨⟨fun x => (fun _ => x, ()), fun _ h => h.1 0, ?_⟩⟩, by simp⟩
  intro x
  simp [tensor, power, Box.pi, one, point]

private theorem least (S : Ledger) (hs : Maximal Valid S) (he : (one, 1) ∈ S) (G : Box) :
    ∃ a, (G, a) ∈ S ∧ ∀ b, (G, b) ∈ S → a ≤ b := by
  let R := {a | (G, a) ∈ S}
  have hb : BddBelow R := ⟨0, fun _ h => (hs.prop.fits h).nonneg⟩
  have hn : R.Nonempty := by
    refine ⟨∑ x, G.wt x, extend S hs he G (sum_nonneg fun _ _ => G.nn _) ?_⟩
    intro n H b h
    simpa only [Box.total_power] using (hs.prop.fits h).slice (G.power n)
  have hc : R = {a | 0 ≤ a ∧ ∀ n H b, (H, b) ∈ S →
      (G.power n ⊗₅ H).Fits (a^n * b)} := by
    ext a
    refine ⟨fun h => ⟨(hs.prop.fits h).nonneg, ?_⟩, fun h => extend S hs he G h.1 h.2⟩
    intro n
    induction n with
    | zero =>
      intro H b h
      simpa only [Box.total_power, pow_zero] using (hs.prop.fits h).slice (G.power 0)
    | succ n ih =>
      intro H b hb
      let f : Map (G.power (n+1) ⊗₅ H) (G.power n ⊗₅ G ⊗₅ H) :=
        ⟨fun x => (fun j => x.1 j.succ, x.1 0, x.2),
         fun _ h => ⟨fun j => Fin.cases h.2.1 h.1 j, h.2.2⟩, fun x => by
          change (∏ i, G.wt (x.1 i)) * _ ≤ (∏ j : Fin n, G.wt (x.1 j.succ)) * (_ * _)
          rw [Fin.prod_univ_succ]
          exact le_of_eq (by ring)⟩
      rw [pow_succ, mul_assoc]
      exact f.fits (ih _ _ (hs.prop.prod h hb))
  have closed : IsClosed R := by
    rw [hc, Set.ofPred_and]
    refine isClosed_Ici.inter ?_
    unfold Fits
    simp only [Set.ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le continuous_const ((continuous_id.pow _).mul continuous_const)
  exact ⟨_, closed.csInf_mem hn hb, fun _ h => csInf_le hb h⟩

/-- Make a given power bound exact as an upper estimate. -/
theorem exists_le (G : Box) (a : ℝ) (h : ∀ n, (G.power n).Fits (a^n)) :
    ∃ V : Price, V.v G ≤ a := by
  let S : Ledger := {p | ∃ n, Nonempty (Map p.1 (G.power n)) ∧ p.2 = a^n}
  have hS : Valid S := by
    constructor
    · rintro X r ⟨n, ⟨f⟩, hr⟩
      change r = _ at hr
      exact hr.symm ▸ f.fits (h n)
    · rintro X Y r s ⟨n, ⟨f⟩, hr⟩ ⟨m, ⟨g⟩, hs⟩
      exact ⟨n+m, ⟨(f.prod g).trans (Map.join G n m)⟩, by rw [pow_add, ← hr, ← hs]⟩
  obtain ⟨L, sub, hl⟩ : ∃ L, S ⊆ L ∧ Maximal Valid L := by
    refine zorn_subset_nonempty {L | Valid L} ?_ S hS
    intro c hc chain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · rintro X x ⟨A, hA, ha⟩
      exact (show Valid A from hc hA).fits ha
    · rintro X Y x y ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
      obtain ⟨D, hD, h₁, h₂⟩ := chain.directedOn A hA B hB
      exact ⟨D, hD, (show Valid D from hc hD).prod (h₁ ha) (h₂ hb)⟩
  have he : (one, 1) ∈ L := sub ⟨0, ⟨⟨fun _ => Fin.elim0, fun _ _ => trivial,
    fun _ => by simp [one, point, power, Box.pi]⟩⟩, by simp⟩
  choose v hv hv' using least L hl he
  refine ⟨⟨v, fun X => hl.prop.fits (hv X),
      fun X Y => hv' _ _ (hl.prop.prod (hv X) (hv Y)), ?_⟩,
    hv' G a (sub ⟨1, ⟨⟨fun x _ => x, fun _ h => h 0, fun _ => by simp [power, Box.pi]⟩⟩,
      by simp⟩)⟩
  intro X r hr hr'
  apply hv'
  refine extend L hl he X hr fun n H b hb => (hr' n H).mono ?_
  exact mul_le_mul_of_nonneg_left (hv' H b hb) (pow_nonneg hr n)

end Price
end Shannon.Lines
