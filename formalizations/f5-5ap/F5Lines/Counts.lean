module

public import F5Lines.Packed

/-!
# Counting marked and plain weights

First count one color in 36 digits, one per rank residue and number
of marks. Move the counts into 276 wider digits, indexed by 23R + 12N
modulo 276. Since N ≤ 22 this index distinguishes (R modulo 12, N).
The eleventh power makes the independent choices for the eleven colors.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Finset
open scoped Classical

def tree (a b : ℕ) : ℕ → (Stats → ℕ) → ℕ
  | 0, f => f start
  | t+1, f => tree a b t fun s => a * f s + b * (f (put 1 s) + f (put 2 s))

def radix : ℕ := 2^960
def degree (r n : ℕ) := 23*r + 12*n

def index (s : Stats) := 3*(s.r % 12) + s.num

def offset (j : ℕ) := 960 * degree (j/3) (j%3)

def packed (a b t : ℕ) :=
  let x := tree a b t fun s => 1 <<< (96 * index s)
  eleventh (960*276) (repack 96 offset x 36)

def coeff (x j : ℕ) := readDigit 960 x (degree 2 j % 276)

def collect (x : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => collect x f j + if 6 ≤ j then f j * coeff x j else 0

def hits (a b t : ℕ) := collect (packed a b t) id 23
def loss (a b t : ℕ) := collect (packed a b t) (fun _ => 1) 23
def plainMass (a b t : ℕ) := 11 * (a+2*b)^(t*11) - loss a b t

/-- The four numerical checks, with all denominators cleared. -/
def bonusCheck (a t m δ : ℕ) : Bool :=
  decide ((a+200)^(t*11) + 1 < radix) &&
  decide (2 * 11^(m+1) * ((a+200)*10^10 + δ)^(t*11*(m+1)) <
    (m+1) * hits a 100 t * plainMass a 100 t ^ m * (10^10)^(t*11*(m+1)))

variable (a b t : ℕ)

theorem tree_eq (f : Stats → ℕ) :
    tree a b t f = ∑ w : Chunk t, localWeight a b w * f (stats w) := by
  induction t generalizing f with
  | zero => simp [localWeight, stats, tree]
  | succ t ih =>
    rw [tree, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Letter)),
      Fintype.sum_prod_type, sum_comm (s := univ (α := Letter))]
    refine sum_congr rfl fun w _ => ?_
    have aux (d : Letter) : let v := ((Fin.consEquiv (fun _ : Fin (t+1) => Letter)) (d, w))
        localWeight a b v * f (stats v) = cost a b d * localWeight a b w * f (put d (stats w)) := by
      dsimp only [localWeight]
      rw [Fin.prod_univ_succ, stats]
      have ht : Fin.tail ((Fin.consEquiv (fun _ : Fin (t+1) => Letter)) (d, w)) = w := by
        funext j
        simp [Fin.tail, Fin.consEquiv_apply]
      simp [Fin.consEquiv_apply, ht]
    rw [Fin.sum_univ_three, aux, aux, aux]
    have h (s) : put 0 s = s := rfl
    simp [cost, h]
    ring

private theorem size (h : (a+2*b)^(t*11) + 1 < radix) :
    (∑ v : Chunk t, localWeight a b v) + 1 < 2^96 := by
  rw [local_total]
  by_contra! e
  have hb : 2^95 ≤ (a+2*b)^t := by omega
  have hu := Nat.pow_le_pow_left hb 11
  rw [← pow_mul, ← pow_mul] at hu
  have hl : radix ≤ 2^(95*11) := by decide +kernel
  exact (Nat.lt_of_succ_lt h).not_ge (hl.trans hu)

private theorem offset_eq (v : Chunk t) : offset (index (stats v)) =
    960 * degree ((stats v).r % 12) (stats v).num := by
  have := num_le v
  unfold offset index degree
  omega

def residues {t : ℕ} (w : Word t) := ∑ c, (stats (w c)).r % 12

theorem packed_eq (h : (a+2*b)^(t*11) + 1 < radix) :
    packed a b t = (∑ w : Word t, weight a b w * radix ^ degree (residues w) (N w)) %
      (radix ^ 276 - 1) := by
  have hi (v : Chunk t) : index (stats v) < 36 := by
    have := num_le v
    unfold index
    omega
  unfold packed
  rw [tree_eq]
  simp only [Nat.one_shiftLeft, pow_mul, repack_eq _ _ offset (size a b t h) hi,
    offset_eq, eleventh_eq]
  rw [← radix]
  have e (x : ℕ) : x^11 = ∏ _ : Hue, x := by simp [Hue]
  rw [e _, Fintype.prod_sum (fun (_ : Hue) (w : Chunk t) =>
    localWeight a b w * radix ^ degree ((stats w).r % 12) (stats w).num)]
  apply congrArg (· % (radix^276-1))
  refine sum_congr rfl fun w _ => ?_
  simp only [weight, prod_mul_distrib, prod_pow_eq_pow_sum, degree, sum_add_distrib,
    ← mul_sum, residues, N]

theorem degree_eq {r n j : ℕ} (hn : n ≤ 22) (hj : j < 23) :
    degree r n % 276 = degree 2 j % 276 ↔ r % 12 = 2 ∧ n = j := by
  unfold degree
  omega

theorem coeff_eq (h : (a+2*b)^(t*11) + 1 < radix) {j} (hj : j < 23) :
    coeff (packed a b t) j =
      ∑ w : Word t, if R w % 12 = 2 ∧ N w = j then weight a b w else 0 := by
  rw [coeff, readDigit_eq, ← radix, packed_eq _ _ _ h,
    cyclic _ _ (by rw [total]; exact h) _ _ (by decide)]
  refine sum_congr rfl fun w _ => ?_
  have e : R w % 12 = residues w % 12 := sum_nat_mod _ _ _
  simp only [degree_eq (N_le w) hj, e]

theorem collect_eq (h : (a+2*b)^(t*11) + 1 < radix) (f : ℕ → ℕ) :
    collect (packed a b t) f 23 = ∑ w : Word t, if good w then f (N w) * weight a b w else 0 := by
  have e (x n : ℕ) : collect x f n =
      ∑ j ∈ range n, if 6 ≤ j then f j * coeff x j else 0 := by
    induction n with
    | zero => simp [collect]
    | succ n ih => rw [collect, sum_range_succ, ih]
  rw [e]
  trans ∑ j ∈ range 23, ∑ w : Word t, if N w = j then
    (if good w then f (N w) * weight a b w else 0) else 0
  · refine sum_congr rfl fun j hj => ?_
    rw [coeff_eq _ _ _ h (mem_range.mp hj), mul_sum]
    have hh (g : Word t → ℕ) : (if 6 ≤ j then ∑ i, g i else 0) =
        ∑ i, if 6 ≤ j then g i else 0 := by simp [sum_ite_irrel]
    rw [hh]
    refine sum_congr rfl fun w _ => ?_
    by_cases e : N w = j
    · subst j
      by_cases hc : 6 ≤ N w <;> simp [good, hc]
    · simp [e]
  · rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    simp only [sum_ite_eq, mem_range, Nat.lt_succ_of_le (N_le w), ↓reduceIte]

theorem counts (h : (a+2*b)^(t*11) + 1 < radix) :
    (layer t a b).mass true = (hits a b t : ℝ) ∧
    (layer t a b).mass false = (plainMass a b t : ℝ) := by
  have e : loss a b t = removed a b t := by simp [loss, collect_eq a b t h, removed]
  have p := plain_eq a b t
  refine ⟨by rw [marked_eq, hits, collect_eq a b t h]; rfl, ?_⟩
  have hn : 0 ≤ (layer t a b).mass false :=
    sum_nonneg fun _ _ => (ambient t a b).nn _
  have hp : removed a b t ≤ 11 * (a+2*b)^(t*11) := by
    exact_mod_cast (show (removed a b t : ℝ) ≤ ((11 * (a+2*b)^(t*11) : ℕ) : ℝ) by linarith)
  rw [plainMass, e, Nat.cast_sub hp]
  exact eq_sub_of_add_eq p

end Shannon.Lines.Mark
