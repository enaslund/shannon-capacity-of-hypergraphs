module

public import Shannon.Gates
public import Shannon.SeedBound

@[expose] public section

/-!
# Lower prices on the seven-coordinate seed

The ten mask lists are the same ones used in the proof of the seed.
Every nonsingleton row uses its full vector of shares. Out-of-range
binary shares are clipped to one. Invalid vectors of shares default to
putting all weight on the first term, so no side condition on the tape
is needed for soundness.
-/

namespace Shannon.Ledger

open Tensor (Global Graph)
open Schedule (sevenA sevenB sevenC sevenRows rowMass weight)
variable {T : Graph} {V : Global T} {h x : ℝ → ℝ} {φ : ℕ → ℝ}

def monomial (f : ℕ → Expr) (m : ℕ) : ℕ → Expr
  | 0 => []
  | j+1 => if m.testBit j then monomial f m j else add (monomial f m j) (f j)

lemma monomial_est {f : ℕ → Expr} {v : ℕ → ℝ} (F : ∀ j, Est φ (f j) (v j))
    (m n : ℕ) : Est φ (monomial f m n)
      (∏ j ∈ Finset.range n, if m.testBit j then 1 else v j) := by
  induction n with
  | zero => simpa [monomial] using Est.one φ
  | succ j ih =>
    rw [monomial,Finset.prod_range_succ]
    split
    · simpa using ih
    · exact ih.mul (F j)

def shares (n : ℕ) (t : Array ℕ) (off : ℕ) : Fin n → ℕ :=
  let w := fun j : Fin n => t[off+j.val]?.getD 0
  if (List.ofFn w).sum = 10^12 then w else fun j => if j.val = 0 then 10^12 else 0

private theorem shares_sum {n : ℕ} (hn : 0 < n) (t : Array ℕ) (off : ℕ) :
    ∑ j, freq (shares n t off j) = 1 := by
  have hw : ∑ j, shares n t off j = 10^12 := by
    simp only [shares, List.sum_ofFn]
    split
    next h => exact h
    next =>
      let k : Fin n := ⟨0,hn⟩
      have he (j : Fin n) : j.val = 0 ↔ j = k :=
        ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
      simp [he]
  unfold freq
  rw [← Finset.sum_div,← Nat.cast_sum,hw]
  norm_num

def piece (i : ℕ) (e : Expr) : Expr :=
  if i = 0 then [] else scale (frac i) (add e (constQ (lg (10^12) i)))

private lemma piece_le (h₀ : φ 0 = 1) (i : ℕ) (e : Expr) :
    value φ (piece i e) ≤ freq i * (value φ e + rightBound (1 / freq i)) := by
  unfold piece
  split
  next hi => simp [value,hi,freq]
  next hi =>
    rw [value_scale,cast_frac,value_add,value_constQ h₀]
    apply mul_le_mul_of_nonneg_left _ (by unfold freq; positivity)
    apply add_le_add le_rfl
    rw [freq,one_div,inv_div]
    have hh := lg_le (10^12) i (by norm_num) (Nat.pos_of_ne_zero hi)
    norm_num at hh ⊢
    exact hh

private lemma value_fold (φ : ℕ → ℝ) (es : List Expr) :
    value φ (es.foldr add []) = (es.map (value φ)).sum := by
  induction es with
  | nil => simp [value]
  | cons a es ih => simp [ih]

def vectorMix {n : ℕ} (t : Array ℕ) (off : ℕ) (e : Fin n → Expr) : Expr :=
  let w := shares n t off
  (List.ofFn fun j => piece (w j) (e j)).foldr add []

private lemma vectorMix_est (h₀ : φ 0 = 1) {n : ℕ} (hn : 0 < n)
    {e : Fin n → Expr} {a : Fin n → ℝ} (E : ∀ j, Est φ (e j) (a j))
    (t : Array ℕ) (off : ℕ) : Est φ (vectorMix t off e) (∑ j, a j) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨Finset.sum_pos (fun j _ => (E j).1) Finset.univ_nonempty,?_⟩
  let w := shares n t off
  have hh := weighted_log_sum (a := a) (w := fun j => freq (w j))
    (lower := fun j => value φ (e j)) (fun j => (E j).1)
    (fun j => by unfold freq; positivity) (shares_sum hn t off) (fun j => (E j).2)
  rw [vectorMix,value_fold,List.map_ofFn,List.sum_ofFn]
  exact (Finset.sum_le_sum (fun j _ => piece_le h₀ (w j) (e j))).trans hh


def rowPrice (f : ℕ → Expr) (t : Array ℕ) (r : Fin 10) (off : ℕ) : Expr :=
  vectorMix t off (fun j : Fin (sevenRows r).length => monomial f ((sevenRows r).get j) 7)

private lemma rowPrice_est (h₀ : φ 0 = 1) {f : ℕ → Expr} {v : ℕ → ℝ}
    (F : ∀ j, Est φ (f j) (v j)) (t : Array ℕ) (r : Fin 10) (off : ℕ) :
    Est φ (rowPrice f t r off) (rowMass v (sevenRows r)) := by
  have hp : ∀ i, 0 < (sevenRows i).length := by decide
  have eq (ms : List ℕ) : rowMass v ms = ∑ j, weight v (ms.get j) := by
    rw [rowMass,← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [eq]
  exact vectorMix_est h₀ (hp r) (fun j => monomial_est F ((sevenRows r).get j) 7) t off

/-- The first seven entries are the gate for A and, for B then C, the
inner gate, free share and outer gate. The remaining 47 entries are the
full share vectors for rows 0, 1, 3, 4, 6, 8 and 9, in order. Singleton
rows have only one possible normalized weight. -/
def sevenPrice (f : ℕ → Expr) (t : Array ℕ) : Expr × Expr × Expr :=
  let row := rowPrice f t
  let read := fun i : ℕ => t[i]?.getD 0
  let a := gate (read 0) (row 0 7) (row 7 54)
  let b := gate (read 3) (row 1 14)
    (mixture (min (read 2) (10^12)) (row 8 44) (gate (read 1) (row 2 54) (row 3 19)))
  let c := gate (read 6) (row 4 29)
    (mixture (min (read 5) (10^12)) (row 9 49) (gate (read 4) (row 5 54) (row 6 34)))
  (a,b,c)

private theorem join_est {a b : ℝ} {e f : Expr} (h₀ : φ 0 = 1) (i : ℕ)
    (A : Est φ e a) (B : Est φ f b) : Est φ (mixture (min i (10^12)) e f) (a+b) :=
  ⟨add_pos A.1 B.1, mixture_le h₀ (min_le_right _ _) A.1 B.1 A.2 B.2⟩

theorem sevenPrice_est (G : Good V h x φ) {f : ℕ → Expr} {v : ℕ → ℝ}
    (F : ∀ j, Est φ (f j) (v j)) (t : Array ℕ) :
    Est φ (sevenPrice f t).1 (sevenA V v) ∧
    Est φ (sevenPrice f t).2.1 (sevenB V v) ∧
    Est φ (sevenPrice f t).2.2 (sevenC V v) := by
  let read := fun i : ℕ => t[i]?.getD 0
  have row := rowPrice_est G.zero F t
  exact ⟨Est.gate G (read 0) (row 0 7) (row 7 54),
    Est.gate G (read 3) (row 1 14) (join_est G.zero (read 2) (row 8 44)
      (Est.gate G (read 1) (row 2 54) (row 3 19))),
    Est.gate G (read 6) (row 4 29) (join_est G.zero (read 5) (row 9 49)
      (Est.gate G (read 4) (row 5 54) (row 6 34)))⟩

end Shannon.Ledger
