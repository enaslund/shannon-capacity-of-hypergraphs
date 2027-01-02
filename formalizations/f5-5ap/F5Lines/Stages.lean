module

public import F5Lines.Blocks
public import F5Lines.Soundness
public import F5Lines.Bonus

/-!
# Running the signed blocks on the integer grid

The seed costs at most target². A triple of price at most two on
each side of the block gives the bound 4 target² at every later step.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Cert

variable {V : Price}

theorem square (h : V.v zeroSum ≤ target) : V.v zeroSum ^ 2 ≤ target ^ 2 :=
  pow_le_pow_left₀ (V.nn _) h _

theorem seed (h : V.v zeroSum ≤ target) : first.Good V := by
  have hd : initial.Sound V := by
    constructor
    · simp only [initial, Data.cost, div_self Mpos.ne', Nat.cast_zero, zero_div]
      refine ⟨zero_le_one, zero_le_one, zero_le_one, le_rfl, ?_⟩
      refine (mul_le_mul_of_nonneg_right (Table.seed V) (V.nn _)).trans ?_
      rw [← pow_two]
      refine (square h).trans_eq ?_
      simp only [target, M, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · exact .inl rfl
  exact hd.advance (by decide +kernel)

theorem stage_gain (V : Price) (i : ℕ) (t : Triple) :
    Gain V ((stage i t).threshold / 100) ((stage i t).bonus/E) := by
  rw [show (E:ℝ) = 10^12 by norm_num [E]]
  unfold stage
  dsimp only
  split
  · by_cases hi : i = 1
    · simp only [hi, ↓reduceIte]; exact Mark.bonus₁ V
    · simp only [hi, ↓reduceIte]; exact Mark.bonusOdd V
  · by_cases hi : i = 2
    · simp only [hi, ↓reduceIte]; exact Mark.bonus₂ V
    · simp only [hi, ↓reduceIte]; exact Mark.bonusEven V

theorem cost_eq (i : ℕ) (t : Triple) : (stage i t).cost = 4*target^2 := by
  have eq : (stage i t).half = 4*targetN^2 := by unfold stage; dsimp; split <;> rfl
  rw [Data.cost, eq]
  simp only [target, M, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem stage_price {t : Triple} (ht : t.Good V) (hf : first.Good V) (i : ℕ) :
    let d := stage i t
    V.v (Table.block (d.a/M) (d.b/M) (d.c/M) (d.f/M)) ≤ 2 * (V.v zeroSum * 2) := by
  let h := (t.h:ℝ)/S
  let l := (t.l:ℝ)/S
  let e := (t.e:ℝ)/S
  let x := (first.h:ℝ)/S
  let y := (first.e:ℝ)/S
  have hh : 0 ≤ h := by unfold h; positivity
  have hl : 0 ≤ l := by unfold l; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have upper {u v r : ℝ} (hp : V.v (H u v r) ≤ 2) :
      V.v (H h l e) * (V.v zeroSum * V.v (H u v r)) ≤ 2*(V.v zeroSum*2) :=
    mul_le_mul ht (mul_le_mul_of_nonneg_left hp (V.nn _))
      (mul_nonneg (V.nn _) (V.nn _)) (by norm_num)
  unfold stage
  dsimp only
  split
  · have hf' : V.v (H x x y) ≤ 2 := hf
    refine le_trans ?_ ((Table.odd V hh hl he hx hy).trans (upper hf'))
    apply le_of_eq
    congr 2
    all_goals
      simp only [M, h, l, e, x, y, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      ring
  · refine le_trans ?_ ((Table.even V hh hl he).trans (upper ht))
    apply le_of_eq
    congr 2
    all_goals
      simp only [M, h, l, e, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
      ring

theorem sound_stage (h : V.v zeroSum ≤ target) {t : Triple} (ht : t.Good V) (i : ℕ) :
    (stage i t).Sound V := by
  refine ⟨⟨by positivity, by positivity, by positivity, by positivity, ?_⟩, .inr (stage_gain V i t)⟩
  rw [cost_eq]
  refine (mul_le_mul_of_nonneg_right (stage_price ht (seed h) i) (V.nn _)).trans ?_
  linarith only [square h]

theorem initial_steps (h : V.v zeroSum ≤ target) : third.Good V ∧ fourth.Good V := by
  have h₂ : second.Good V := (sound_stage h (seed h) 1).advance (by decide +kernel)
  have h₃ : third.Good V := (sound_stage h h₂ 2).advance (by decide +kernel)
  exact ⟨h₃, (sound_stage h h₃ 3).advance (by decide +kernel)⟩

theorem tail_impossible (h : V.v zeroSum ≤ target) {k i : ℕ} {t : Triple}
    (ht : t.Good V) (hc : chain k i t = true) : False := by
  induction k generalizing t i with
  | zero =>
    rw [chain, decide_eq_true_eq] at hc
    exact Triple.stop ht hc
  | succ k ih =>
    rw [chain, Bool.and_eq_true] at hc
    exact ih ((sound_stage h ht i).advance hc.1) hc.2

theorem branch_impossible (h : V.v zeroSum ≤ target) {m : Move} {i : ℕ}
    (hd : m.d.Sound V) (hf : m.Fails V) (hc : branch m i = true) : False := by
  rw [branch, Bool.and_eq_true] at hc
  exact tail_impossible h (m.good hd hc.1 hf) hc.2

end Shannon.Lines.Cert
