module

public import Shannon.MarkedReduction

@[expose] public section

/-!
# Simultaneous row tests for adjacent ranks

Each rank uses a prefix of the same finite list of rows. We read a
zero after the end of the list so that the length stays out of the
geometric definitions. The estimates below only use existing rows.

A flag is retained on a missed upper, or cut when its lower is hit.
The last test is always on the upper. A binary word is promoted on
a miss between two runs of successful cuts.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


abbrev Rows (E : Type) [AddCommGroup E] [Module F E] := ℕ → Form E
abbrev Draw (E : Type) [AddCommGroup E] [Module F E] (n : ℕ) := Fin n → Form E

def read (A : Draw E n) (i : ℕ) := if h : i < n then A ⟨i,h⟩ else 0
def next (A : Rows E) : Rows E := fun i => A (i+1)
def prepend (a : Form E) (A : Rows E) : Rows E := fun i => Nat.casesOn i a A

lemma first_row (n : ℕ) (f : Rows E → ℝ) :
    𝔼 A : Draw E (n+1), f (read A) =
      𝔼 a, 𝔼 B : Draw E n, f (prepend a (read B)) := by
  let e : Form E × Draw E n ≃ Draw E (n+1) := Fin.consEquiv (fun _ : Fin (n+1) => Form E)
  rw [← Fintype.expect_equiv e (fun p => f (prepend p.1 (read p.2))) _ ?_,
    ← Finset.univ_product_univ,Finset.expect_product]
  rintro ⟨a,B⟩
  congr 1
  funext i
  cases i with
  | zero => simp [prepend,e,read]
  | succ i =>
    by_cases hi : i < n
    · change read B i = read (Fin.cons (α := fun _ => Form E) a B) (i+1)
      rw [read,read,dite_eq_left hi,dite_eq_left (Nat.succ_lt_succ hi)]
      exact (Fin.cons_succ (α := fun _ => Form E) a B ⟨i,hi⟩).symm
    · simp [read,prepend,hi]

def play : ℕ → Rows E → Flag E → Prop
  | 0, A, X => active (A 0) X
  | r+1, A, X => ¬hit (A 0) X.2 ∨ (hit (A 0) X.1 ∧ play r (next A) (cut (A 0) X))

def run : ℕ → Rows E → Flag E → Prop
  | 0, A, X => hit (A 0) X.1
  | r+1, A, X => hit (A 0) X.1 ∧ run r (next A) (cut (A 0) X)

def promote : ℕ → Rows E → Flag E → Prop
  | 0, A, X => ¬hit (A 0) X.1 ∧ run 2 (next A) X
  | r+1, A, X => hit (A 0) X.1 ∧ promote r (next A) (cut (A 0) X)

def dyad (d : ℕ) : ℝ := 1/2^d

lemma dyad_pos (d : ℕ) : 0 < dyad d := by unfold dyad; positivity
lemma dyad_le (d : ℕ) : dyad d ≤ 1 :=
  (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
lemma dyad_succ (d : ℕ) : dyad (d+1) = dyad d / 2 := by
  rw [dyad,dyad,pow_succ,div_mul_eq_div_div]

def product (j : ℕ) : ℕ → ℝ
  | 0 => 1-dyad j
  | r+1 => (1-dyad (j+r+1))*product j r

lemma product_nonneg (j r : ℕ) : 0 ≤ product j r := by
  induction r with
  | zero => exact sub_nonneg.mpr (dyad_le _)
  | succ r ih => exact mul_nonneg (sub_nonneg.mpr (dyad_le _)) ih

lemma product_le (j r : ℕ) : product j r ≤ 1 := by
  induction r with
  | zero => exact sub_le_self _ (dyad_pos _).le
  | succ r ih =>
    exact (mul_le_of_le_one_left (product_nonneg _ _) (sub_le_self _ (dyad_pos _).le)).trans ih

lemma product_lower (j r : ℕ) : 1-2*dyad j+dyad (j+r) ≤ product j r := by
  induction r with
  | zero => simp only [product,Nat.add_zero]; linarith
  | succ r ih =>
    have q := mul_le_mul_of_nonneg_left (product_le j r) (dyad_pos (j+r)).le
    rw [← Nat.add_assoc j r 1,product,dyad_succ]
    linarith

lemma run_prob {X : Flag E} (hr : r < n) (h : Module.finrank F X.1 = j+r) :
    𝔼 A : Draw E n, ind (run r (read A) X) = product j r := by
  induction r generalizing X n with
  | zero =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => ind (run 0 A X))]
    change (𝔼 a, 𝔼 _ : Draw E n, ind (hit a X.1)) = _
    simp_rw [Fintype.expect_const]
    exact prob_hit h
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [← Nat.add_assoc] at h
    rw [first_row n (fun A => ind (run (r+1) A X)),product,dyad,← prob_hit h,Finset.expect_mul]
    apply mean_eq
    intro a
    by_cases ha : hit a X.1
    · change (𝔼 B : Draw E n, ind (hit a X.1 ∧ run r (read B) (cut a X))) = _
      simp only [ha,true_and,ih (n := n) (by omega) (X := cut a X) (rank_cut ha h)]
      simp [ind]
    · change (𝔼 B : Draw E n, ind (hit a X.1 ∧ run r (read B) (cut a X))) = _
      simp [ind,ha]

def share (j r : ℕ) := dyad (j+2) * product j (r+2)

lemma promote_prob {X : Flag E} (hr : r+3 < n) (h : Module.finrank F X.1 = j+2+r) :
    𝔼 A : Draw E n, ind (promote r (read A) X) = share j r := by
  induction r generalizing X n with
  | zero =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => ind (promote 0 A X))]
    change (𝔼 a, 𝔼 B : Draw E n, ind (¬hit a X.1 ∧ run 2 (read B) X)) = _
    simp_rw [ind_and,← Finset.mul_expect,run_prob (by omega : 2 < n) h,← Finset.expect_mul,
      prob_miss h]
    rfl
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => ind (promote (r+1) A X))]
    have e : share j (r+1) = (1-dyad (j+2+r+1))*share j r := by
      unfold share
      rw [show r+1+2=r+2+1 by omega,product,show j+(r+2)+1=j+2+r+1 by omega]
      ring
    rw [← Nat.add_assoc] at h
    rw [e,dyad,← prob_hit h,Finset.expect_mul]
    apply mean_eq
    intro a
    by_cases ha : hit a X.1
    · change (𝔼 B : Draw E n, ind (hit a X.1 ∧ promote r (read B) (cut a X))) = _
      simp only [ha,true_and,ih (n := n) (by omega) (X := cut a X) (rank_cut ha h)]
      simp [ind]
    · change (𝔼 B : Draw E n, ind (hit a X.1 ∧ promote r (read B) (cut a X))) = _
      simp [ind,ha]

end Shannon.Layer.Active.Chain
