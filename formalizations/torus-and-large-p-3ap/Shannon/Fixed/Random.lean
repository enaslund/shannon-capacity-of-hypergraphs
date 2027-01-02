module

public import Shannon.Fixed.Weights

@[expose] public section

/-! # Independent random triples

A uniform cyclic permutation at each draw gives the same marginal
in the three positions. The test in each digit has sum m−1.
-/

namespace Shannon.Dyad
open Finset
noncomputable section

variable {m n : ℕ}

abbrev Draw (m : ℕ) := Triple m × Fin 3
abbrev Sample (m n : ℕ) := Fin n → Draw m

def Triple.turn (e : Triple m) : Triple m := ⟨e.b,e.c,e.a,by have := e.total; omega⟩

def draw (w : Draw m) :=
  if w.2 = 0 then w.1 else if w.2 = 1 then w.1.turn else w.1.turn.turn

def read (f : Triple m → Fin m) (w : Sample m n) : Word m n := fun i => f (draw (w i))

namespace Peak
variable (P : Peak m)

def chance (w : Draw m) := P.μ w.1 / 3

lemma chance_nonneg (w) : 0 ≤ P.chance w := div_nonneg (P.prob.1 _) (by norm_num)

lemma chance_total (n : ℕ) : ∑ w : Sample m n, mass P.chance w = 1 := by
  rw [mass_total,Fintype.sum_prod_type]
  have h (i : Triple m) : ∑ j, P.chance (i,j) = P.μ i := by
    rw [Fin.sum_univ_three]; unfold chance; ring
  simp only [h,P.prob.2,one_pow]

abbrev Position (f : Triple m → Fin m) := f = Triple.a ∨ f = Triple.b ∨ f = Triple.c

lemma chance_at {f : Triple m → Fin m} (hf : Position f) (i : Fin m) :
    ∑ w, (if f (draw w) = i then P.chance w else 0) = P.p i := by
  rw [Fintype.sum_prod_type,p,marginal]
  apply sum_congr rfl
  intro e _
  rw [Fin.sum_univ_three]
  rcases hf with rfl|rfl|rfl
  all_goals
    norm_num [draw,Triple.turn,Triple.avg,chance,Pi.single_apply]
    split_ifs <;> ring

lemma sample_at {f : Triple m → Fin m} (hf : Position f) (x : Word m n) :
    ∑ w, (if read f w = x then mass P.chance w else 0) = mass P.p x := by
  have h := Fintype.prod_sum fun (i : Fin n) (w : Draw m) =>
    if f (draw w) = x i then P.chance w else 0
  simp only [Fintype.prod_ite_zero,P.chance_at hf] at h
  unfold mass
  rw [h]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with e h h
  · rfl
  · exact (h fun i => congrFun e i).elim
  · exact (e (funext h)).elim
  rfl

lemma sample_sum {f : Triple m → Fin m} (hf : Position f) (g : Word m n → ℝ) :
    ∑ w : Sample m n, mass P.chance w * g (read f w) = ∑ x, mass P.p x * g x := by
  simp_rw [← P.sample_at hf,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

variable {B : Type} [Fintype B] [DecidableEq B]

lemma sample_hit {f : Triple m → Fin m} (hf : Position f) (S : Finset (B × Word m n)) :
    ∑ i, ∑ w : Sample m n, (if (i,read f w) ∈ S then mass P.chance w else 0) =
    ∑ x ∈ S, mass P.p x.2 := by
  have h (i : B) := P.sample_sum hf (fun x : Word m n => if (i,x) ∈ S then 1 else 0)
  simp only [mul_ite,mul_zero,mul_one] at h
  simp_rw [h]
  rw [← Fintype.sum_prod_type (fun x : B × Word m n =>
    if x ∈ S then mass P.p x.2 else 0)]
  simp

end Peak
end
end Shannon.Dyad
