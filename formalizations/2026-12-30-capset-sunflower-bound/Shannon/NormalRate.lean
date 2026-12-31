module

public import Shannon.NormalPrice

@[expose] public section

/-!
# Six successive projection bounds

At rank d, the flat part has ranks from zero through d. Use the
previously proved prices up to d−1, and the plane estimate at d itself.
The rational coefficients below expand the resulting finite recursion.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Projective
open scoped Classical BigOperators

namespace Normal

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E]
  {G : Model β} {w : β → ℝ} {V : Global cap} {d : ℕ}

def factor (V : Global cap) : ℕ → ℝ
  | 0 => 1/2
  | 2 =>
      81/256
      + 5/512 * capacity C3
      + 21/512 * pt V 2
  | 3 =>
      27105909/83886080
      + 1887481/167772160 * capacity C3
      + 4725/33554432 * pt V 2
      + 315/16384 * pt V 3
  | 4 =>
      918020804235573/2814749767106560
      + 67954205225657/5629499534213120 * capacity C3
      + 198391843125/1125899906842624 * pt V 2
      + 302715/549755813888 * pt V 3
      + 9765/1048576 * pt V 4
  | 5 =>
      63363239315760134571525813/193428131138340667952988160
      + 4827882267184270996252217/386856262276681335905976320 * capacity C3
      + 15097965662373605932725/77371252455336267181195264 * pt V 2
      + 26876560671576315/37778931862957161709568 * pt V 3
      + 38757285/72057594037927936 * pt V 4
      + 615195/134217728 * pt V 5
  | 6 =>
      35746415513830415161530074108684578853301/108890357414700308308279874378165827665920
      + 2762216367387501263562200786204226334009/217780714829400616616559748756331655331840 * capacity C3
      + 8924939505096507855050275084217387445/43556142965880123323311949751266331066368 * pt V 2
      + 17022483923829624895214029821435/21267647932558653966460912964485513216 * pt V 3
      + 28638441055972771561125/40564819207303340847894502572032 * pt V 4
      + 9922480155/75557863725914323419136 * pt V 5
      + 78129765/34359738368 * pt V 6
  | _ => 3/10 + capacity C3/10

def table (V : Global cap) (n d : ℕ) :=
  if d ≤ n then slope V * factor V d / den d else planeRate V / den d

private lemma start (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i) :
    ∀ d, Charge V G w E d (table V 1 d) := by
  intro d L s t f h
  obtain _|_|d := d
  · simpa [table,factor,div_eq_mul_inv] using h.charge V g hw f
  · simpa [table,factor,planeRate] using h.plane_charge V g hw f
  rw [table,ite_eq_right (by omega)]
  exact h.plane_charge V g hw f

private lemma next (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, Charge V G w E i (table V d i))
    (e : improved V (table V d) (d+1) = slope V * factor V (d+1) / den (d+1)) :
    ∀ i, Charge V G w E i (table V (d+1) i) := by
  intro i
  by_cases hi : i = d+1
  · subst i
    rw [table,ite_eq_left le_rfl,← e]
    exact project g hw h _
  rw [show table V (d+1) i = table V d i by
    unfold table
    split_ifs <;> first | rfl | omega]
  exact h i

set_option maxHeartbeats 2400000 in
private lemma rank2 (V : Global cap) :
    improved V (table V 1) 2 = slope V * factor V 2 / den 2 := by
  norm_num [improved,run,evolve,table,volume,den,factor,planeRate]
  ring

set_option maxHeartbeats 2400000 in
private lemma rank3 (V : Global cap) :
    improved V (table V 2) 3 = slope V * factor V 3 / den 3 := by
  norm_num [improved,run,evolve,table,volume,den,factor,planeRate]
  ring

set_option maxHeartbeats 2400000 in
private lemma rank4 (V : Global cap) :
    improved V (table V 3) 4 = slope V * factor V 4 / den 4 := by
  norm_num [improved,run,evolve,table,volume,den,factor,planeRate]
  ring

set_option maxHeartbeats 2400000 in
private lemma rank5 (V : Global cap) :
    improved V (table V 4) 5 = slope V * factor V 5 / den 5 := by
  norm_num [improved,run,evolve,table,volume,den,factor,planeRate]
  ring

set_option maxHeartbeats 2400000 in
private lemma rank6 (V : Global cap) :
    improved V (table V 5) 6 = slope V * factor V 6 / den 6 := by
  norm_num [improved,run,evolve,table,volume,den,factor,planeRate]
  ring

theorem six (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i) :
    Charge V G w E 6 (slope V * factor V 6 / den 6) := by
  have h₁ := start (E := E) V g hw
  have h₂ := next g hw h₁ (rank2 V)
  have h₃ := next g hw h₂ (rank3 V)
  have h₄ := next g hw h₃ (rank4 V)
  have h₅ := next g hw h₄ (rank5 V)
  rw [← rank6]
  exact project g hw h₅ _

lemma factor_pos (V : Global cap) : 0 ≤ factor V 6 := by
  have := one_le_capacity C3_diag
  have hg : 0 ≤ capacity C3 := zero_le_one.trans this
  have a := (pt_bounds V 2).1
  have b := (pt_bounds V 3).1
  have c := (pt_bounds V 4).1
  have d := (pt_bounds V 5).1
  have e := (pt_bounds V 6).1
  rw [factor]
  positivity

end Normal

def normalRate (V : Global cap) := slope V * Normal.factor V 6

lemma normalRate_nonneg (V : Global cap) : 0 ≤ normalRate V :=
  mul_nonneg (slope_nonneg V) (Normal.factor_pos V)

theorem Attached.normal_charge {E β : Type} [AddCommGroup E] [Module F E] [Finite E]
    {G : Model β} {w : β → ℝ} {L : β → Flag E} {s t : Finset β} {d : ℕ}
    (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i) (hd : 6 ≤ d)
    (f : System d G L s) (h : Attached G L s t) :
    cost V G w t + normalRate V / den d * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t) :=
  h.lift_charge V g hw (fun _ _ _ x y => Normal.six V g hw x y) hd f

end Shannon.Layer.Active
