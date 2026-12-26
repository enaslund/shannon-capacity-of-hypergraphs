module

public import Shannon.TripleTip
public import Shannon.WebSelector

@[expose] public section

/-!
# The basic rows of the extended capset ledger

The proof handles the binary, mixture, shell, slope and selector rows,
the tail, the three-position comparison and nine interval charges. The signed
products are handled in WebSchedules and WebCheck.
No search or optimizer is a trusted part of this reduction.
-/
namespace Shannon.Web
open Tensor (Global)
open Target Target.Nested Ledger CapPrice

def body (l : Ledger.Line) : CapLedger.Line :=
  let i := l.arg 2
  match l.arg 1 with
  | 2 => ⟨0,0,0,0,0,target i⟩
  | 3 => ⟨0,1,2,0,0,binary i⟩
  | 4 => ⟨0,3,4,0,0,binary i⟩
  | 5 => ⟨5,0,0,0,0,mix 64 1 128 1 i⟩
  | 6 => ⟨8,1,0,0,0,mix 64 1 1 1 i⟩
  | 7 => ⟨6,7,0,0,0,mix 48 1 48 1 i⟩
  | 8 => ⟨5,6,7,8,9,CapShell.shell i (l.arg 3) (l.arg 4) (l.arg 5) (l.arg 6)⟩
  | 10 => ⟨9,10,0,0,0,slopeLine i⟩
  | 11 => advance (i%4) (l.arg 3)
  | 12 => ⟨33,9,0,0,0,CapFull.tailRow⟩
  | 13 => Selector.line (Selector.role i) (fun j => l.arg (j+3))
  | 9 => ⟨36,0,0,0,0,CapPrice.residual TripleTip.output 2⟩
  | _ => ⟨i%9,0,0,0,0,CapFull.endpoint (i%9) (l.arg 1 = 50)⟩

noncomputable section
variable (V : Global cap) (k : ℝ) (Y : ℕ → ℝ) {h x : ℝ → ℝ}

def tip := S V (Target.K V 4 4 2) 1

/-- Slots 0–10 and 36 have a fixed interpretation. Slot 9 is the supremum
of feasible layer fractions at this same valuation. -/
def price (j : ℕ) : ℝ :=
  if j ≤ 10 then CapFull.price V k (CapFull.best V) j
  else if j = 36 then rightBound (tip V) else Y j

private lemma tip_box : |rightBound (tip V)| ≤ 40 := by
  have h₁ : 4 ≤ Target.K V 4 4 2 := ternary.lower V ![4,4,2] 0
  have h₂ := K_upper V 4 4 2 (by norm_num) (by norm_num) (by norm_num)
  have hp : 1 ≤ tip V := ordered.lower V ![Target.K V 4 4 2,1] 1
  have he := ordered.upper V (w := ![Target.K V 4 4 2,1])
    (by intro i; fin_cases i <;> simp; linarith)
  have ht : tip V ≤ Target.K V 4 4 2 + 1 := by
    simpa [tip,S,Fin.sum_univ_two] using he
  have h := Real.log_le_log (zero_lt_one.trans_le hp)
    (show tip V ≤ 2^40 by linarith)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [rightBound,abs_of_nonneg (div_nonneg (Real.log_nonneg hp) lp.le)]
  exact (div_le_iff₀ lp).mpr h

variable (sun : 1.5833 ≤ capacity S2)
include sun

private lemma box (hi : capacity C3 ≤ 2.242214) :
    CapFull.best V ∈ Set.Icc (0.35:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := CapFull.best_box V (by linarith) sun
  exact ⟨by linarith,by linarith⟩

lemma prices_ok (hi : capacity C3 ≤ 2.242214)
    (hk : k ∈ Set.Icc (0.0956:ℝ) 0.25) (hy : ∀ i, |Y i| ≤ 40) :
    ∀ i, |price V k Y i| ≤ 40 := by
  intro i
  unfold price
  split
  · exact CapFull.price_bounds V hk (box V sun hi) (by linarith) _
  split
  · exact tip_box V
  exact hy i

set_option maxHeartbeats 1200000 in
lemma basic (hi : capacity C3 ≤ 2.242214) (mh : MinProfile (Binary.s V) h x)
    (hk : k ∈ Set.Icc (0.0956:ℝ) 0.25) (hs : supports (CapFull.best V) k h)
    (seed : Seed V (price V k Y)) (defs : Selector.Formulas V (price V k Y))
    (l : Ledger.Line) : (body l).cost h x (rightBound (capacity C3)) (price V k Y) ≤ 0 := by
  have hp : 0 < vP V := by linarith [(vP_bounds V).1]
  have hm : 0 < vM V := by linarith [(vM_bounds V).1]
  have hu : 0 < u V := by linarith [(ordinary_bounds V).1]
  have he := box V sun hi
  have hcap : capacity C3 ≤ 2.24222 := by linarith
  have pos := CapFull.positive V hk he hcap
  unfold body
  dsimp only
  split
  · exact target_ok (good_prices mh _ _ _ _ _ _) rfl _
  · exact binary_ok (good_prices mh _ _ _ _ _ _) hu hp rfl rfl rfl _
  · exact binary_ok (good_prices mh _ _ _ _ _ _) hu hm rfl rfl rfl _
  · exact mix_ok (u := y V) (v := u V) rfl (pos 5) rfl rfl
      64 1 128 1 _ (by decide) (by norm_num [u_eq])
  · exact mix_ok (u := f V) (v := vP V) rfl (pos 8) rfl rfl
      64 1 1 1 _ (by decide) (by norm_num [vP])
  · exact mix_ok (u := r V) (v := E V) rfl (pos 6) rfl rfl
      48 1 48 1 _ (by decide) (by norm_num [E])
  · exact CapShell.shell_ok (η := CapFull.best V) mh (pos 9)
      (CapFull.best_layers V (pos 9)) _ _ _ _ _
  · exact slope_ok (good_prices mh _ _ _ _ _ _) rfl rfl rfl (pos 9) hs _
  · exact advance_ok mh seed (by omega) _
  · exact finish_ok hi seed rfl
  · exact Selector.sound mh defs _ _
  · exact residual_ok (TripleTip.sound (good_prices mh _ _ _ _ _ _)) rfl
  · apply CapFull.endpoint_ok V hk he hcap rfl (l.arg 2 % 9)
    change price V k Y (l.arg 2 % 9) = _
    rw [price,ite_eq_left (by omega)]

end
end Shannon.Web
