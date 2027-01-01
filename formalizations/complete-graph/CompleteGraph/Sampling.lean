module

public import CompleteGraph.Transfer

@[expose] public section

/-!
# Independent colors at all ordinary letters

A trial selects three shapes and three marks. At each ordinary letter
use the same independent row draw in the three slots. The marginal in
a single slot needs only its color counts and the distribution of its
marked shapes. The reference samples every letter from the ordinary law.
-/

noncomputable section
namespace Shannon.Complete.Trial

open Finset

abbrev Color := Fin 7
abbrev Row := Fin 30

variable {I S : Type} [Fintype I] [Fintype S]

/-- Data of a single slot for each member of the mixture. -/
structure Draw (I S : Type) where
  shape : I → S
  mark : I → Color
  row : I → Row → Color

/-- The marginal information needed for one slot. -/
structure Law (S : Type) where
  freq : S → Color → ℝ
  nn : ∀ s c, 0 ≤ freq s c
  total : ∀ s, ∑ c, freq s c = 1
  factor : S → Color → ℝ
  pos : ∀ s c, 0 < factor s c
  weight : S → ℝ
  nonneg : ∀ s, 0 ≤ weight s

def uniform (_ : Row) : ℝ := 1/30

lemma uniform_nonneg (x : Row) : 0 ≤ uniform x := by unfold uniform; norm_num

lemma uniform_sum : ∑ x, uniform x = 1 := by norm_num [uniform,Row]

def prob {n : ℕ} (p : I → ℝ) (a : I × (Fin n → Row)) : ℝ :=
  p a.1 * joint (fun _ => uniform) a.2

omit [Fintype I] in
theorem prob_nonneg {n : ℕ} {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (a : I × (Fin n → Row)) :
    0 ≤ prob p a :=
  mul_nonneg (hp _) (joint_nonneg _ (fun _ => uniform_nonneg) _)

theorem prob_sum {p : I → ℝ} (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ a : I × (Fin n → Row), prob p a = 1 := by
  simp [Fintype.sum_prod_type,prob,← mul_sum,joint_const,uniform_sum,hp]

namespace Draw

variable (D : Draw I S) (L : Law S) (p : I → ℝ)

/-- Marked frequencies are bounded after dividing by the likelihood factor. -/
def Marked := Marginal
  (fun i => p i / L.factor (D.shape i) (D.mark i))
  (fun i => (D.shape i,D.mark i)) (fun q => L.weight q.1 * L.freq q.1 q.2)

def Ordinary := ∀ i, Marginal uniform (D.row i) (L.freq (D.shape i))

variable {n : ℕ}

def ask (x : Fin n) (a : I × (Fin n → Row)) : S × (Fin n → Color) :=
  (D.shape a.1, fun j => if j = x then D.mark a.1 else D.row a.1 (a.2 j))

def reference (L : Law S) (q : S × (Fin n → Color)) :=
  L.weight q.1 * joint (fun _ => L.freq q.1) q.2

def dirac (c k : Color) : ℝ := if k = c then 1 else 0

def target (L : Law S) (x : Fin n) (s : S) (c : Color) (i : Fin n) : Color → ℝ :=
  if i = x then dirac c else L.freq s

omit [Fintype S] in
lemma target_nn (x : Fin n) (s : S) (c : Color) (u : Fin n → Color) :
    0 ≤ joint (target L x s c) u := by
  apply joint_nonneg
  intro i k
  by_cases e : i = x
  · simp only [target,e,ite_true,dirac]
    split <;> norm_num
  · simpa [target,e] using L.nn s k

omit [Fintype S] in
lemma target_sum (x : Fin n) (s : S) (u : Fin n → Color) :
    ∑ c, L.freq s c * joint (target L x s c) u = joint (fun _ => L.freq s) u := by
  have e (c : Color) : joint (target L x s c) u =
      dirac c (u x) * ∏ j ∈ univ.erase x, L.freq s (u j) := by
    unfold joint
    rw [← mul_prod_erase _ _ (mem_univ x)]
    congr 1
    · simp [target]
    · exact prod_congr rfl fun j hj => by simp [target,(mem_erase.mp hj).1]
  simp_rw [e, ← mul_assoc]
  rw [← sum_mul]
  simp [dirac,mul_ite,joint]
  exact mul_prod_erase _ (fun j => L.freq s (u j)) (mem_univ _)

lemma projection (hp : ∀ i, 0 ≤ p i) (h : D.Marked L p) (ho : D.Ordinary L) (x : Fin n) :
    Marginal (fun a : I × (Fin n → Row) =>
        prob p a / L.factor (D.shape a.1) (D.mark a.1)) (D.ask x) (reference L) := by
  intro g hg
  let b (q : S × Color) := ∑ u, joint (target L x q.1 q.2) u * g (q.1,u)
  have hb (q) : 0 ≤ b q := sum_nonneg fun _ _ =>
    mul_nonneg (target_nn _ _ _ _ _) (hg _)
  refine le_trans ?_ ((h b hb).trans ?_)
  · rw [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    let f (j : Fin n) (r : Row) := if j = x then D.mark i else D.row i r
    have h1 (j) : Marginal uniform (f j) (target L x (D.shape i) (D.mark i) j) := by
      by_cases hj : j = x
      · intro v _
        simp [f,hj,target,dirac,← sum_mul,uniform_sum,ite_mul]
      · simpa [f,target,hj] using ho i
    have h2 := Marginal.power h1 (fun _ => uniform_nonneg)
    specialize h2 (fun u => g (D.shape i,u)) (fun _ => hg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2
      (div_nonneg (hp i) (L.pos _ _).le))
    rw [mul_sum]
    refine sum_le_sum fun u _ => le_of_eq ?_
    simp only [prob,ask,f]
    ring
  · rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_le_sum fun s _ => le_of_eq ?_
    simp only [b,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    simp only [← mul_assoc,← sum_mul]
    simp only [mul_assoc, ← mul_sum, target_sum, reference]

end Draw
end Shannon.Complete.Trial
