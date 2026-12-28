module

public import Shannon.SignedLine
public import Shannon.ActiveLayer
public import Shannon.CapPair

@[expose] public section

/-!
# Initial signed price and symmetrization

At the first rank we keep the full signed price of the two equal
arms. On a ternary line, swapping the first two letters and averaging
gives a lower estimate with equal weights on those letters.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target

variable (V : Global cap) {q : ℝ}

def gateValue (q : ℝ) := A V 1 (2+q) (2+q)

lemma gate_bounds (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1 ≤ gateValue V q ∧ gateValue V q ≤ 4 :=
  ⟨signed.lower V ![1,2+q,2+q] 0,
   (Layer.pair_le V zero_lt_one (show 0 < 2+q by positivity)).trans (by linarith)⟩

lemma balance {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    K V ((a+b)/2) ((a+b)/2) c ≤ K V a b c := by
  have h : K V b a c ≤ K V a b c := by
    let f : Fin 3 → Fin 3 := ![1,0,2]
    rw [K,K,ternary.eq V ⟨2,hc⟩,ternary.eq V ⟨2,hc⟩]
    refine V.transport _ _ ⟨f,?_,?_⟩
    · change ∀ i j k : Fin 3, C3 (f i) (f j) (f k) → C3 i j k
      unfold f C3
      decide
    · intro i
      change Fin 3 at i
      fin_cases i <;> rfl
  have h' : K V ((a+b)/2) ((a+b)/2) c ≤ 1/2*K V a b c + 1/2*K V b a c := by
    apply ternary.mix V _ _ (by norm_num) (by norm_num)
    all_goals intro i; fin_cases i <;> simp <;> linarith
  linarith only [h,h']

end Shannon.Axial
