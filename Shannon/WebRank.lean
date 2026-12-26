module

public import Shannon.WebSlope

@[expose] public section

/-!
# Late rank instructions for a general dimension-five construction

The scalar at dimension five must come from the same construction as
the earlier prices. All higher ranks through 32 are derived from it.
-/
namespace Shannon.Web
open Tensor (Global)
open Target Ledger CapPrice CapFull Flags Layer.Active
attribute [local instance] Shannon.Flags.wordModule

/-- Retention at the fourth selector. -/
def p₄ : ℚ := 1-1/32+3/32^2-2/32^3

def push (n i : ℕ) : Term :=
  if n = 0 then
    Lift.plus i (Lift.scaled (4*(129/128)*p₄) (Term.slot 1))
      (Term.lit (48*(129/128)*(1-p₄)))
  else Lift.higher (fun _ => i) (n+6)

/-- The extension at rank n+6 uses two quantities, the previous signed
value and the new input. No other price is used by this term. -/
def advance (n i : ℕ) : CapLedger.Line :=
  let a := 25+2*n
  ⟨a,a,a,a+1,a,expression (push n i)⟩

noncomputable section
variable {V : Global cap} {h x : ℝ → ℝ} {Y : ℕ → ℝ}

/-- Express the selected fraction using the ordinary rank-five coordinates. -/
def adjust (w : ℝ) := ((p₄:ℝ)*w + 12*(1-p₄) - 12/32) * (32/31)

def atRank (V : Global cap) (w : ℝ) (n : ℕ) :=
  if n = 0 then w else later V (adjust w) n

def input (V : Global cap) (w : ℝ) (n : ℕ) :=
  CapFull.extend (n+6) (later V (adjust w) n)

theorem selected (w : ℝ) :
    CapFull.active 5 (adjust w) = (p₄:ℝ)*w/24576 + (1-(p₄:ℝ))/2048 := by
  norm_num [CapFull.active,adjust,p₄]
  ring

/-- A feasible dimension-five fraction and the associated log prices. -/
def Seed (V : Global cap) (Y : ℕ → ℝ) : Prop :=
  ∃ w : ℝ, 12 ≤ w ∧ (0 ≤ CapFull.active 5 (adjust w) ∧ CapFull.active 5 (adjust w) ≤ 1/2) ∧
    (∀ (ι : Type) [Fintype ι], Bound (ι → F) V 5 (CapFull.active 5 (adjust w))) ∧
    (∀ n : ℕ, n ≤ 4 → Y (25+2*n) = rightBound (atRank V w n)) ∧
    (∀ n : ℕ, n ≤ 3 → Y (25+2*n+1) = rightBound (input V w n))

private theorem rank_pos {w : ℝ} (hw : 12 ≤ w) : ∀ n, 0 < atRank V w n
  | 0 => lt_of_lt_of_le (by norm_num : (0:ℝ) < 12) hw
  | n+1 => lt_of_lt_of_le (by norm_num : (0:ℝ) < 12)
      (signed.lower V ![12,input V w n,input V w n] 0)

private theorem advance_value {φ : ℕ → ℝ} (G : Good V h x φ)
    {w : ℝ} (hw : 12 ≤ w) {n : ℕ} (hn : n ≤ 3)
    (hu' : φ 2 = rightBound (atRank V w n)) (hv' : φ 5 = rightBound (input V w n))
    (h₃ : φ 3 = rightBound (atRank V w n)) (h₄ : φ 4 = rightBound (atRank V w n))
    (h₆ : φ 6 = rightBound (atRank V w n)) (i : ℕ) :
    value φ (advance n i).expr ≤ 0 := by
  let u := atRank V w n
  let t := input V w n
  have hu : 0 < u := rank_pos hw n
  have ht : 0 < t := by
    by_cases h : n = 0
    · subst n
      norm_num [t,input,CapFull.extend,later,adjust,p₄]
      linarith
    change 0 < CapFull.extend (n+6) (later V (adjust w) n)
    have hu' : 0 < later V (adjust w) n := by simpa [u,atRank,h] using hu
    have a : 0 < 1-2*((1:ℝ)/2^(n+6)) := by
      interval_cases n <;> norm_num
    unfold CapFull.extend
    positivity
  let σ := ![u,u,u,t,u]
  have hs : ∀ j, Est φ (unit (j.val+2)) (σ j) := by
    intro j
    fin_cases j
    · exact slot hu hu'
    · exact slot hu h₃
    · exact slot hu h₄
    · exact slot ht hv'
    · exact slot hu h₆
  have b := Term.sound G hs (push n i)
  have e : (push n i).eval V σ = t :=
    by
      unfold push
      split
      next h =>
        subst n
        norm_num [Lift.plus,Lift.scaled,Term.eval,σ,t,u,atRank,input,later,adjust,CapFull.extend,p₄]
        ring
      next h =>
        have eq : t = CapFull.extend (n+6) u := by simp [u,t,input,atRank,h]
        rw [eq]
        exact Lift.higher_eq V u _ _ (by omega) _ _ _ _
  rw [e] at b
  exact residual_ok b hv'

theorem advance_ok (mh : MinProfile (Binary.s V) h x) (seed : Seed V Y)
    {n : ℕ} (hn : n ≤ 3) (i : ℕ) :
    (advance n i).cost h x (rightBound (capacity C3)) Y ≤ 0 := by
  obtain ⟨w,hw,_,_,p,q⟩ := seed
  have e := p n (by omega)
  exact advance_value (good_prices mh _ _ _ _ _ _) hw hn e (q n hn) e e e i

theorem finish_ok (hi : capacity C3 ≤ 2.242214) (seed : Seed V Y)
    (he : Y 9 = rightBound (best V)) :
    CapLedger.Line.cost h x (rightBound (capacity C3)) Y ⟨33,9,0,0,0,tailRow⟩ ≤ 0 := by
  obtain ⟨w,hw,box,hb,p,_⟩ := seed
  have ht := tail_of_five (by linarith) box hb
  exact tail_ok (w := later V (adjust w) 4) rfl (rank_pos hw 4) ht (p 4 (by decide)) he

end
end Shannon.Web
