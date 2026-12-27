module

public import Shannon.AdmArena

@[expose] public section

/-!
# Products with two auxiliary signed factors

The first letter belongs to the graph whose price we are estimating.
It is followed by two signed letters, each either specified or unrestricted.
An unrestricted coordinate contributes exactly one since each auxiliary
has value one.
-/

namespace Shannon.Adm.Partition

open Tensor Region

variable {ι : Type} {V : Global adm} {P : Prices ℝ}

lemma Tree.zero {w : ℕ → ℝ} (hp : Honest V P) (hz : ∀ i, w i = 0) (t : Tree) :
    t.run P w = 0 := by
  have zero_price {κ : Type} [Fintype κ] (M : Model κ) (v : κ → ℝ) (hv : ∀ i, v i = 0) :
      M.price V v ≤ 0 :=
    (M.upper V (fun i => (hv i).ge)).trans (by simp [hv])
  induction t with
  | leaf i => exact hz i
  | pair s j a b ha hb =>
    rw [run,ha,hb]
    cases s
    · have h := hp.plus 0 0 le_rfl le_rfl
      exact (h.2.trans_eq (zero_add _)).antisymm h.1
    · have h := hp.sun j 0 0 le_rfl le_rfl
      exact (h.2.trans (zero_price Target.ordered _ (by intro i; fin_cases i <;> rfl))).antisymm h.1
  | tri j a b c ha hb hc =>
    rw [run,ha,hb,hc]
    have h := hp.tri j 0 0 0 le_rfl le_rfl le_rfl
    exact (h.2.trans (zero_price Target.signed _ (by intro i; fin_cases i <;> rfl))).antisymm h.1
  | quad j a b c d ha hb hc hd =>
    rw [run,ha,hb,hc,hd]
    have h := hp.quad j 0 0 0 0 le_rfl le_rfl le_rfl le_rfl
    exact (h.2.trans (zero_price evenModel _ (by intro i; fin_cases i <;> rfl))).antisymm h.1

def choices : Option Sign → List Sign
  | none => [0,1,2]
  | some i => [i]

def incl {τ : Type} (one : τ) (x : Sign → τ) : Option Sign → τ
  | none => one
  | some i => x i

def unit (V : Global adm) (x : Sign → ℝ) := Nonneg x ∧ Target.signed.price V x = 1

lemma choice_cover {x : Sign → ℝ} (h : unit V x) (i : Option Sign) :
    Covers V (ground Target.signed x) id (choices i) (incl 1 x i) := by
  cases i with
  | some i => exact singleton V _ h.1 i
  | none =>
    refine (whole _ _ h.1 h.2).2.weaken ?_
    intro j _
    fin_cases j <;> decide

/-- Four codes per signed position, with code 3 for a whole fiber. -/
def letter (i : ℕ) : Option Sign := if i % 4 = 3 then none else some (Fin.ofNat 3 (i % 4))

end Shannon.Adm.Partition
