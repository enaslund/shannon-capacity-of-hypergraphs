module

public import CompleteGraph.Directions
public import CompleteGraph.RankCost
public import CompleteGraph.CubeLaw

@[expose] public section

/-!
# Expected rank increases at the first three letters

Only the first three independent draws matter for these lower bounds.
Their joint probabilities have denominator 30³.
-/

namespace Shannon.Complete.Trial.Rank
open Finset Table

variable {n : ℕ}

private lemma head_sum (p : Color → ℝ) (g : (Fin (n+1) → Color) → ℝ) :
    ∑ u, joint (fun _ => p) u * g u =
      ∑ x, p x * ∑ v : Fin n → Color, joint (fun _ => p) v * g (Fin.cons x v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Color)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [joint,Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,joint,mul_assoc]
  rfl

lemma prefix_three (hn : 3 ≤ n) (p : Color → ℝ) (hp : ∑ x, p x = 1) (g : Color → Color → Color → ℝ) :
    (∑ u : Fin n → Color,
      joint (fun _ => p) u * g (u (ix hn 0)) (u (ix hn 1)) (u (ix hn 2))) =
      ∑ x, p x * ∑ y, p y * ∑ z, p z * g x y z := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n = m+3 := ⟨n-3,by omega⟩
  subst n
  change (∑ u : Fin (m+3) → Color, joint (fun _ => p) u *
    g (u 0) (u (Fin.succ 0)) (u (Fin.succ (Fin.succ 0)))) = _
  simp only [head_sum,Fin.cons_zero,Fin.cons_succ,← sum_mul,joint_const,hp,one_pow,one_mul]

def score (P : Profiles) (b : Bool) (j : Fin 3) :=
  sumN fun s => amount P b s *
    sumN fun x => Table.count P s x *
      sumN fun y => Table.count P s y *
        sumN fun z => Table.count P s z * credit (long s) j x y z

def totalScore (P : Profiles) (j : Fin 3) := 2*score P false j + score P true j

theorem score_le {P : Profiles} (h : Counts P) (hn : 3 ≤ n) (b : Bool) (j : Fin 3) :
    (score P b j:ℝ) / ((scale:ℝ)*30^3) ≤ increment (law h b) long (ix hn j) := by
  unfold score increment
  rw [sumN_eq,Nat.cast_sum,sum_div]
  refine sum_le_sum fun s _ => ?_
  let L := law h b
  let g (x y z : Color) := (credit (long s) j x y z:ℝ)
  have hc (u : Fin n → Color) : g (u (ix hn 0)) (u (ix hn 1)) (u (ix hn 2))
      ≤ flag (long s) u (ix hn j) := credit_le hn _ _ _
  have k := sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hc u) (joint_nonneg _ (fun _ c => L.nn s c) u)
  rw [prefix_three hn _ (L.total s) g] at k
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k (L.nonneg _))
  simp only [sumN_eq,Nat.cast_mul,Nat.cast_sum,g,L,law,mul_sum,sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

end Shannon.Complete.Trial.Rank
