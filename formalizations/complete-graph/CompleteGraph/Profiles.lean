module

public import CompleteGraph.Weighted
public import Shannon.FlowerLedger

@[expose] public section

/-!
# Weighted binary profiles

The zeroth entry of a contact table is a prescribed distribution on
the two letters. It is treated exactly like the other entries until
the final estimate. Thus a single calculation gives a lower bound at
**every** positive weight.

We reuse the contact laws, the logarithm estimates and the arithmetic
of Shannon.Flower. Here the valuation can have an arbitrary target.
-/

noncomputable section
namespace Shannon.Complete
open Tensor Target Real

/-- A line below the log of the binary capacity as a function of log weight. -/
def Profile (p h : ℝ) := ∀ t : ℝ, 0 < t → h + p * log t ≤ log (F t)

namespace Profiles
open Flower.Wide Flower.Stream

structure Table (T : Graph) (b : Book) where
  V : Global T
  x : ℕ → (g : Kind) → g.Index → ℝ
  law : ∀ i g, Contact (g.model.price V) (b.freq i g) (x i g)

namespace Table
variable {b : Book} {T : Graph}

def make (b : Book) (V : Global T) : Table T b := by
  have H (i : ℕ) (g : Kind) := (g.model.contactLaws V).exists_contact
    (p := b.freq i g) (fun j => (b.freq_pos i g j).le) (b.sum_freq i g)
  exact ⟨V, fun i g => (H i g).choose, fun i g => (H i g).choose_spec⟩

variable (M : Table T b)

theorem pos (i : ℕ) (g : Kind) (j : g.Index) : 0 < M.x i g j :=
  (b.freq_pos i g j).trans_le ((M.law i g).le j)

theorem le (i : ℕ) (g : Kind) (j : g.Index) : M.x i g j ≤ 1 :=
  (g.model.lower M.V (M.x i g) j).trans_eq (M.law i g).unit

def coord : ℕ → ℝ
  | j + 8 =>
    let i := j/4
    let g := b.kind i
    M.x i g (Panel.entry g (j%4))
  | _ => 1

def wallet : Wallet := ⟨fun i => log (M.coord i),0,fun _ => 0⟩

theorem bounds (j : ℕ) :
    1/5000000000000000000 ≤ M.coord j ∧ M.coord j ≤ 1 := by
  match j with
  | i+8 => exact ⟨(b.freq_low _ _ _).trans ((M.law _ _).le _),M.le _ _ _⟩
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => norm_num [coord]

theorem bounded (i : ℕ) : |M.wallet.price i| ≤ (radius:ℝ) := by
  have h := M.bounds i
  have hp : 0 < M.coord i := lt_of_lt_of_le (by norm_num) h.1
  have e : (2:ℝ)^radius ≤ exp (radius:ℝ) := by
    have d : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    simpa using (pow_le_pow_left₀ (by norm_num) d radius).trans_eq
      (exp_nat_mul 1 radius).symm
  change |log (M.coord i)| ≤ _
  rw [abs_of_nonpos (log_nonpos hp.le h.2),← log_inv, log_le_iff_le_exp (inv_pos.mpr hp)]
  exact le_trans ((inv_le_comm₀ hp (by positivity)).mpr
    (le_trans (by norm_num [radius]) h.1)) e

abbrev Valid := Quote.Valid M.wallet

theorem coord_slot (i : ℕ) (g : Kind) (h : b.kind i = g) (j : g.Index) :
    M.coord (b.slot i g j) = M.x i g j := by
  have tie : M.x i g (b.representative i g j) = M.x i g j := by
    unfold Book.representative
    split
    next he =>
      exact Kind.tied (M.law i g) (b.freq_pos i g) (b.sum_freq i g)
        (by simp only [Book.freq,he.1])
    · rfl
  have hk : g.size ≤ 4 := by cases g <;> decide
  rw [← tie]
  let l := b.representative i g j
  have hl : l.val < 4 := l.isLt.trans_le hk
  rw [Book.slot,coord,show (4*i+l.val)/4 = i by omega,show (4*i+l.val)%4 = l.val by omega]
  subst g
  rw [show Panel.entry (b.kind i) l.val = l from Fin.ext (Nat.mod_eq_of_lt l.isLt)]

theorem point (i : ℕ) (g : Kind) (j : g.Index) : M.Valid (b.atPoint i g j) (M.x i g j) := by
  unfold Book.atPoint
  split
  next h =>
    exact (Quote.valid_key (M.pos i g j) (congrArg log (M.coord_slot i g h j))).1
  · exact (M.pos i g j).le

theorem coeff (i : ℕ) (g : Kind) (j : g.Index) :
    M.Valid (b.coeff i g j) (b.freq i g j / M.x i g j) := by
  unfold Book.coeff
  split
  next h =>
    rw [div_eq_mul_inv]
    exact (Quote.Valid.ratio (b.total_pos i g)).mul
      (Quote.valid_key (M.pos i g j) (congrArg log (M.coord_slot i g h j))).2
  · exact (div_pos (b.freq_pos i g j) (M.pos i g j)).le

theorem form (g : Kind) (c : ℕ) {a : g.Index → Quote} {u : g.Index → ℝ}
    (h : ∀ j, M.Valid (a j) (u j)) :
    M.Valid (b.form g c a) (g.model.price M.V u) := by
  have e := Kind.contact_order (M.law (c/2) g) (side c)
  refine Quote.Valid.mono ?_ (e.support u fun i => (h i).nonneg)
  refine collect_sum (L := M.Valid) (fun x y => x.add y) ?_
  intro j
  simpa only [Function.comp_apply,div_mul_eq_mul_div] using
    (M.coeff (c/2) g (g.order (side c) j)).mul (h j)

theorem support {t : ℝ} (ht : 0 < t) :
    let p := b.freq 0 .bin 0
    let q := b.freq 0 .bin 1
    p * log t - (p * log (M.x 0 .bin 0) + q * log (M.x 0 .bin 1)) ≤ log (S M.V t 1) := by
  let u : Kind.bin.Index → ℝ := ![t,1]
  have hu : ∀ i, 0 < u i := by
    change ∀ i : Fin 2, 0 < ![t,1] i
    intro i
    fin_cases i
    · exact ht
    · exact one_pos
  let c := S M.V t 1
  have hc : 0 < c := ht.trans_le (s_left _ _ _)
  have h := (M.law 0 .bin).support u (fun i => (hu i).le)
  let p := b.freq 0 .bin
  let x := M.x 0 .bin
  have term (i : Kind.bin.Index) :
      p i * (log (u i) - log (x i) - log c) ≤ p i * u i / x i / c - p i := by
    have hi := M.pos 0 .bin i
    have a := hu i
    have l := Real.log_le_sub_one_of_pos (show 0 < u i / x i / c from
      div_pos (div_pos a hi) hc)
    rw [log_div (div_pos a hi).ne' hc.ne',log_div a.ne' hi.ne'] at l
    simpa only [mul_sub,mul_one,← mul_div_assoc] using
      mul_le_mul_of_nonneg_left l (b.freq_pos 0 .bin i).le
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  rw [Finset.sum_sub_distrib,← Finset.sum_div,b.sum_freq 0 .bin] at s
  have r := s.trans (sub_nonpos.mpr ((div_le_one hc).mpr h))
  have eq := b.sum_freq 0 .bin
  change (∑ i : Fin 2, p i * (log (u i) - log (x i) - log c)) ≤ 0 at r
  change (∑ i : Fin 2, p i) = 1 at eq
  rw [Fin.sum_univ_two] at r
  have e : p 0+p 1 = 1 := (Fin.sum_univ_two (p : Fin 2 → ℝ)).symm.trans eq
  change p 0 * (log t - log (x 0) - log c) + p 1 * (log 1 - log (x 1) - log c) ≤ 0 at r
  rw [log_one] at r
  change p 0 * log t - (p 0 * log (x 0) + p 1 * log (x 1)) ≤ log c
  linarith only [r,congrArg (· * log c) e]

end Table
end Profiles
end Shannon.Complete
