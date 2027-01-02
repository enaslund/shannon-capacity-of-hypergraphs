module

public import F5Lines.Prices

/-!
# Products and changes of alphabet

If a price for X is too low, there is a code on Xⁿ and an auxiliary
alphabet that violates the proposed bound. Two such witnesses, on Xⁿ
and Yᵐ, give a witness on (X × Y)ᵐⁿ by using rows and columns of a
rectangle. This gives exact multiplicativity.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset

variable {G H K L : Box} {a b : ℝ} {n m : ℕ}

namespace Box.Map

def head (X : Fin (n+1) → Box) :
    Map (Box.pi X) (X 0 ⊗₅ Box.pi fun i : Fin n => X i.succ) :=
  ⟨fun x => (x 0, fun i => x i.succ), fun _ h j => Fin.cases h.1 h.2 j,
   fun x => (Fin.prod_univ_succ (fun i => (X i).wt (x i))).le⟩

def cons (X : Fin (n+1) → Box) :
    Map (X 0 ⊗₅ Box.pi fun i : Fin n => X i.succ) (Box.pi X) where
  f x := Fin.cons (α := fun j => (X j).A) x.1 x.2
  proj x h := by
    simp only [Box.pi, tensor] at x h ⊢
    exact ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩
  le x := by simp [Box.pi, tensor, Fin.prod_univ_succ]

end Box.Map

namespace Price
variable (V : Price)

theorem nn (G : Box) : 0 ≤ V.v G := (V.fits G).nonneg

theorem total (G : Box) : V.v G ≤ ∑ i, G.wt i := by
  apply V.optimal G _ (sum_nonneg fun i _ => G.nn i)
  intro n H
  simpa only [Box.total_power] using (V.fits H).slice (G.power n)

theorem code {ι : Type} [Fintype ι] {w : ι → G.A} (h : G.Indep w) :
    ∑ i, G.wt (w i) ≤ V.v G := V.fits G ι w h

theorem letter (G : Box) (x : G.A) : G.wt x ≤ V.v G := by
  simpa using V.fits G Unit (fun _ => x) (fun _ _ _ _ => rfl)

/-- Induct on the number of copies, absorbing one into the context. -/
theorem test (G : Box) (n : ℕ) (H : Box) : (G.power n ⊗₅ H).Fits (V.v G ^ n * V.v H) := by
  induction n generalizing H with
  | zero =>
    simpa only [Box.total_power, pow_zero] using (V.fits H).slice (G.power 0)
  | succ n ih =>
    let f := (Map.head (fun _ : Fin (n+1) => G)).trans (Map.swap G (G.power n))
    rw [pow_succ, mul_assoc]
    apply ((f.prod (.refl H)).trans (Map.assoc _ _ _)).fits
    exact (ih _).mono (mul_le_mul_of_nonneg_left (V.upper G H) (pow_nonneg (V.nn G) _))

theorem mono (f : Map G H) : V.v G ≤ V.v H :=
  V.optimal G _ (V.nn H) fun n K => ((f.pow n).prod (.refl K)).fits (V.test H n K)

theorem pi_upper (X : Fin n → Box) : V.v (Box.pi X) ≤ ∏ i, V.v (X i) := by
  induction n with
  | zero =>
    have f : Map (Box.pi X) one := ⟨fun _ => (), fun _ _ i => Fin.elim0 i,
      fun _ => by simp [Box.pi, one, point]⟩
    refine (V.mono f).trans ((V.total one).trans ?_)
    change (∑ _ : Unit, (1 : ℝ)) ≤ _
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact (V.mono (Map.head X)).trans ((V.upper _ _).trans
      (mul_le_mul_of_nonneg_left (ih _) (V.nn _)))

theorem pow_upper (G : Box) (n : ℕ) : V.v (G.power n) ≤ V.v G ^ n := by
  simpa [power] using V.pi_upper (fun _ : Fin n => G)

private theorem witness (ha : 0 ≤ a) (h : a < V.v G) :
    ∃ (n : ℕ) (H : Box) (ι : Type) (_ : Fintype ι) (w : ι → (G.power n ⊗₅ H).A),
      (G.power n ⊗₅ H).Indep w ∧ a^n * V.v H <
        ∑ i, (G.power n ⊗₅ H).wt (w i) := by
  by_contra! hn
  exact h.not_ge (V.optimal G a ha fun n H ι _ w hw => hn n H ι _ w hw)

private theorem rectangle {ι κ : Type} [Fintype ι] [Fintype κ]
    {w : ι → (G.power n ⊗₅ K).A} {u : κ → (H.power m ⊗₅ L).A}
    (hw : (G.power n ⊗₅ K).Indep w) (hu : (H.power m ⊗₅ L).Indep u) :
    (∑ i, (G.power n ⊗₅ K).wt (w i)) ^ m * (∑ j, (H.power m ⊗₅ L).wt (u j)) ^ n ≤
      V.v (G ⊗₅ H) ^ (m*n) * (V.v K ^ m * V.v L ^ n) := by
  let P := (G ⊗₅ H).power (m*n) ⊗₅ K.power m ⊗₅ L.power n
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  let f : (Fin m → ι) × (Fin n → κ) → P.A := fun x =>
    (fun t => ((w (x.1 (e.symm t).1)).1 (e.symm t).2,
               (u (x.2 (e.symm t).2)).1 (e.symm t).1),
     fun i => (w (x.1 i)).2, fun j => (u (x.2 j)).2)
  have hf : P.Indep f := by
    intro x hx t v
    apply Prod.ext
    · funext i
      apply hw (fun z => (x z).1 i) _ t v
      exact ⟨fun j => by simpa [f, power, Box.pi, tensor] using (hx.1 (e (i, j))).1, hx.2.1 i⟩
    · funext j
      apply hu (fun z => (x z).2 j) _ t v
      exact ⟨fun i => by simpa [f, power, Box.pi, tensor] using (hx.1 (e (i, j))).2, hx.2.2 j⟩
  have hwt (x : (Fin m → ι) × (Fin n → κ)) :
      P.wt (f x) = (∏ i, (G.power n ⊗₅ K).wt (w (x.1 i))) *
        (∏ j, (H.power m ⊗₅ L).wt (u (x.2 j))) := by
    simp only [P, f, tensor, power, Box.pi]
    rw [← e.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply, prod_mul_distrib]
    rw [prod_comm (f := fun i j => H.wt ((u (x.2 j)).1 i))]
    ring
  refine le_trans ?_ ((V.code hf).trans ((V.upper _ _).trans
    (mul_le_mul (V.pow_upper _ _) ((V.upper _ _).trans
      (mul_le_mul (V.pow_upper _ _) (V.pow_upper _ _) (V.nn _) (pow_nonneg (V.nn _) _)))
      (V.nn _) (pow_nonneg (V.nn _) _))))
  simp only [hwt, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  rw [← Fintype.prod_sum (fun (_ : Fin m) i => (G.power n ⊗₅ K).wt (w i)),
      ← Fintype.prod_sum (fun (_ : Fin n) j => (H.power m ⊗₅ L).wt (u j))]
  simp

theorem prod (G H : Box) : V.v (G ⊗₅ H) = V.v G * V.v H := by
  refine le_antisymm (V.upper G H) ?_
  by_contra! h
  have hp := (V.nn _).trans_lt h
  have hg := pos_of_mul_pos_left hp (V.nn H)
  have hh := pos_of_mul_pos_right hp (V.nn G)
  obtain ⟨a, ha, hg'⟩ := exists_between ((div_lt_iff₀ hh).mpr h)
  have ha' := (div_nonneg (V.nn _) hh.le).trans_lt ha
  obtain ⟨b, hb, hh'⟩ := exists_between ((div_lt_iff₀' ha').mpr ((div_lt_iff₀ hh).mp ha))
  have hb' := (div_nonneg (V.nn _) ha'.le).trans_lt hb
  obtain ⟨n, K, ι, _, w, hw, hx⟩ := V.witness ha'.le hg'
  obtain ⟨m, L, κ, _, u, hu, hy⟩ := V.witness hb'.le hh'
  have aux {x : ℝ} {i : ℕ} {T : Box} {σ : Type} [Fintype σ]
      {R : Box} {c : σ → (T.power i ⊗₅ R).A} (hc : (T.power i ⊗₅ R).Indep c)
      (hh : x ^ i * V.v R < ∑ j, (T.power i ⊗₅ R).wt (c j)) : i ≠ 0 := by
    rintro rfl
    have ht := V.test T 0 R σ _ hc
    rw [pow_zero] at ht hh
    exact hh.not_ge ht
  have hn := aux hw hx
  have hm := aux hu hy
  have hlo := pow_lt_pow_left₀ hx (mul_nonneg (pow_nonneg ha'.le _) (V.nn _)) hm
  have hhi := pow_lt_pow_left₀ hy (mul_nonneg (pow_nonneg hb'.le _) (V.nn _)) hn
  have hlt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hlo.le hhi
    (pow_nonneg (mul_nonneg (pow_nonneg hb'.le _) (V.nn L)) _)
    ((pow_nonneg (mul_nonneg (pow_nonneg ha'.le _) (V.nn K)) _).trans_lt hlo)
  apply (hlt.trans_le (V.rectangle hw hu)).not_ge
  rw [mul_pow, mul_pow (b ^ m), mul_mul_mul_comm, ← pow_mul, ← pow_mul, Nat.mul_comm n m,
    ← mul_pow a b]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (V.nn _) ((div_lt_iff₀' ha').mp hb).le _)
    (mul_nonneg (pow_nonneg (V.nn _) _) (pow_nonneg (V.nn _) _))

end Price
end Shannon.Lines
