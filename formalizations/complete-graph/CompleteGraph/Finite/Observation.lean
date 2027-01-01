module

public import CompleteGraph.Finite.Permutations

@[expose] public section

/-!
# The law of a single question

The verifier only needs to bound the mass of each shape and marked
color. Conditioning gives the full inequality for the revealed list.
-/

noncomputable section
namespace Shannon.Complete.FiniteColumns
open Trial Finset

structure Model (n : ℕ) (S : Type) where
  base : S → Painting n
  weight : S → ℝ
  nn : ∀ s, 0 ≤ weight s
  factor : S → Color → ℝ
  pos : ∀ s c, 0 < factor s c

variable {n : ℕ} {I S : Type}

def N (n : ℕ) := (Fintype.card (Permutation n):ℝ)

lemma Npos (n : ℕ) : 0 < N n := by
  unfold N
  exact_mod_cast (show 0 < Fintype.card (Permutation n) from Fintype.card_pos)

def prob (p : I → ℝ) (j : I × Permutation n) := p j.1 / N n

lemma prob_nn {p : I → ℝ} (h : ∀ i, 0 ≤ p i) (j : I × Permutation n) :
    0 ≤ prob p j := div_nonneg (h _) (Npos _).le

lemma expectation [Fintype I] (n : ℕ) (p f : I → ℝ) :
    ∑ j : I × Permutation n, prob p j * f j.1 = ∑ i, p i * f i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [prob,sum_const,card_univ,nsmul_eq_mul]
  change N n * _ = _
  rw [← mul_assoc,mul_div_cancel₀ _ (Npos n).ne']

lemma prob_one [Fintype I] (n : ℕ) {p : I → ℝ} (hp : ∑ i, p i = 1) :
    ∑ j : I × Permutation n, prob p j = 1 := by
  simpa [hp] using expectation n p (fun _ => 1)

def raw (l : Lane S) (i : Fin n) := if i.val = 0 then l.mark else l.row (Fin.ofNat 30 i.val)

def ord [NeZero n] (x : Fin n) (σ : Permutation n) (i : Fin n) :=
  Fin.ofNat 30 (hit x σ i).val

variable [NeZero n]

lemma raw_eq (l : Lane S) (x : Fin n) (σ : Permutation n) :
    l.colors x (ord x σ) = raw l ∘ hit x σ := by
  ext i
  by_cases e : i = x
  · simp [Lane.colors,e,raw]
  · have h : (hit x σ i).val ≠ 0 := fun h =>
      e ((hit x σ).injective ((Fin.ext h : hit x σ i = 0).trans (hit_zero x σ).symm))
    simp [Lane.colors,e,raw,h,ord]

def observe (f : I → Lane S) (x : Fin n) (j : I × Permutation n) : S × Painting n :=
  ((f j.1).shape,(f j.1).colors x (ord x j.2))

variable (L : Model n S)
omit [NeZero n] in
def reference (q : S × Painting n) : ℝ :=
  L.weight q.1 / N n * ∑ σ : Permutation n, if L.base q.1 ∘ σ = q.2 then 1 else 0

omit [NeZero n] in
lemma reference_nn (q : S × Painting n) : 0 ≤ reference L q :=
  mul_nonneg (div_nonneg (L.nn _) (Npos _).le)
    (sum_nonneg fun _ _ => by split <;> norm_num)

variable [Fintype S]

omit [NeZero n] in
lemma reference_eval (g : S × Painting n → ℝ) :
    ∑ q, reference L q * g q =
      ∑ s, L.weight s / N n * ∑ σ : Permutation n, g (s,L.base s ∘ σ) := by
  classical
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  simp only [reference,mul_assoc,← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

variable [Fintype I] (p : I → ℝ) (f : I → Lane S)

def Marked := Marginal
  (fun i => p i / L.factor (f i).shape (f i).mark)
  (fun i => ((f i).shape,(f i).mark))
  (fun q => L.weight q.1 * (count (L.base q.1) q.2:ℝ) / n)

def Same := ∀ i c, count (n := n) (raw (f i)) c = count (L.base (f i).shape) c

omit [Fintype S] [Fintype I] in
lemma count_pos (h : Same L f) (i : I) : 0 < (count (L.base (f i).shape) (f i).mark:ℝ) := by
  rw [← h,count_eq]
  have : Nonempty {j : Fin n // raw (f i) j = (f i).mark} := ⟨0,by simp [raw]⟩
  exact_mod_cast Fintype.card_pos

theorem projection (h : Same L f) (hm : Marked L p f) (x : Fin n) :
    Marginal (fun j : I × Permutation n =>
      prob p j / L.factor (f j.1).shape (f j.1).mark) (observe f x) (reference L) := by
  intro g hg
  let H (s : S) (c : Color) :=
    masked x (L.base s) c (fun v => g (s,v))
  let pay (q : S × Color) :=
    n * H q.1 q.2 / ((count (L.base q.1) q.2:ℝ) * N n)
  have nn (s c) : 0 ≤ H s c := sum_nonneg fun _ _ => by split <;> simp [hg]
  have pn (q) : 0 ≤ pay q := div_nonneg (mul_nonneg (by positivity) (nn _ _))
    (mul_nonneg (by positivity) (Npos n).le)
  rw [Fintype.sum_prod_type,reference_eval]
  refine le_trans (le_of_eq ?_) ((hm pay pn).trans ?_)
  · refine sum_congr rfl fun i _ => ?_
    let s := (f i).shape
    let c := (f i).mark
    have e : (count (L.base s) c:ℝ) *
        ∑ σ, g (s,raw (f i) ∘ hit x σ) = n * H s c := by
      simpa only [raw,Fin.val_zero,ite_true] using
        conditioning x (raw (f i)) (L.base s) (h i) (fun v => g (s,v))
    simp only [prob,observe,raw_eq,← mul_sum,pay]
    rw [← e]
    have pos := count_pos L f h i
    have dpos := L.pos s c
    have npos := Npos n
    change p i / N n / L.factor s c * _ = p i / L.factor s c * _
    change 0 < (count (L.base s) c:ℝ) at pos
    dsimp only [s,c] at dpos pos ⊢
    field_simp
  · rw [Fintype.sum_prod_type]
    refine sum_le_sum fun s _ => ?_
    have total : ∑ c, H s c = ∑ σ : Permutation n, g (s,L.base s ∘ σ) := by
      unfold H masked
      rw [sum_comm]
      simp
    rw [← total,mul_sum]
    refine sum_le_sum fun c _ => ?_
    by_cases ez : count (L.base s) c = 0
    · simp only [ez,Nat.cast_zero,mul_zero,zero_div,zero_mul]
      exact mul_nonneg (div_nonneg (L.nn _) (Npos n).le) (nn _ _)
    have nc : 0 < (count (L.base s) c:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ez)
    have np := Npos n
    have pn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    unfold pay
    exact le_of_eq (by field_simp)

end Shannon.Complete.FiniteColumns
