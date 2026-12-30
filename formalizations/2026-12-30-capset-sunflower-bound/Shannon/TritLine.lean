module

public import Shannon.RegionNode
public import Shannon.TritContact

@[expose] public section

/-!
# Elementary comparisons on a weighted ternary line

Any two letters may be grouped as the doubled letter of an ordered
position. Cyclically averaging all three weights also gives a supporting
plane at the unit line.
-/

noncomputable section
namespace Shannon.Axial.Trit
open Tensor Target Region

variable {T : Graph} (V : Global T) {a b c d e f : ℝ}

lemma pos (ha : 0 < a) (b c : ℝ) : 0 < K V a b c :=
  ha.trans_le (ternary.lower V ![a,b,c] 0)

lemma mono (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) : K V a b c ≤ K V d e f := by
  apply ternary.mono V
  all_goals intro i; fin_cases i <;> assumption

lemma scale {r : ℝ} (hr : 0 ≤ r) (a b c : ℝ) :
    K V (r*a) (r*b) (r*c) = r*K V a b c := by
  rw [K,K,← ternary.scale V _ hr]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma cycle (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    K V b c a ≤ K V a b c := by
  rw [K,K,ternary.eq V ⟨0,hb⟩,ternary.eq V ⟨0,ha⟩]
  let f : Fin 3 → Fin 3 := ![1,2,0]
  refine V.transport _ _ ⟨f,?_,?_⟩
  · change ∀ i j k : Fin 3, C3 (f i) (f j) (f k) → C3 i j k
    unfold C3 f
    decide
  · intro i
    change Fin 3 at i
    fin_cases i <;> rfl

lemma rotate (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    K V b c a = K V a b c :=
  (cycle V ha hb c).antisymm ((cycle V hc ha b).trans (cycle V hb hc a))

lemma swap (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    K V a b c = K V b a c := by
  suffices h : ∀ {x y : ℝ}, 0 < x → 0 < y → K V x y c ≤ K V y x c from
    (h ha hb).antisymm (h hb ha)
  intro x y hx hy
  rw [K,K,ternary.eq V ⟨0,hx⟩,ternary.eq V ⟨0,hy⟩]
  let f : Fin 3 → Fin 3 := ![1,0,2]
  refine V.transport _ _ ⟨f,?_,?_⟩
  · change ∀ i j k : Fin 3, C3 (f i) (f j) (f k) → C3 i j k
    unfold C3 f
    decide
  · intro i
    change Fin 3 at i
    fin_cases i <;> rfl

lemma group (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    S V (a+b) c ≤ K V a b c := by
  let D : Host (Fin 3) := ⟨C3,![a,b,c]⟩
  have leaf (i : Fin 3) : Has V D (fun x => x = i) (D.w i) :=
    point rfl (by fin_cases i <;> assumption) rfl
  have h : Has V D (fun x => x ≠ 2) (a+b) := by
    refine pair (s := false) (leaf 0) (leaf 1) (by simp) (by simp) ?_
    change ∀ i j k : Fin 2, ∀ x y z : Fin 3, _ → _ → _ → C3 x y z → _
    unfold split C3
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> decide
  have g : Has V D (fun _ => True) (S V (a+b) c) := by
    rw [ordered_value V _ _ hc]
    refine pair (s := true) h (leaf 2) (by simp) (by simp) ?_
    change ∀ i j k : Fin 2, ∀ x y z : Fin 3, _ → _ → _ → C3 x y z → _
    unfold split C3 S2
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> decide
  rw [K,ternary.eq V ⟨0,ha⟩]
  refine g.bound _ id (fun _ _ _ _ _ _ h => h) ?_
  intro x _
  exact Real.coe_toNNReal _ (show 0 ≤ ![a,b,c] x by fin_cases x <;> simp [ha.le,hb.le,hc.le])

theorem plane (V : Global cap) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    capacity C3 * ((a+b+c)/3) ≤ K V a b c := by
  have g : K V 1 1 1 = capacity C3 :=
    (ternary.eq V ⟨0,one_pos⟩).trans (exact_cap V)
  have h : K V (a+b+c) (a+b+c) (a+b+c) ≤ K V a b c + K V (b+c) (c+a) (a+b) := by
    apply ternary.combine V
    all_goals intro i; fin_cases i <;> simp <;> linarith
  have h' : K V (b+c) (c+a) (a+b) ≤ K V b c a + K V c a b := by
    apply ternary.combine V
    all_goals intro i; fin_cases i <;> simp <;> linarith
  have e := scale V (show 0 ≤ a+b+c by positivity) 1 1 1
  rw [mul_one,g] at e
  rw [e] at h
  rw [rotate V hb hc ha,rotate V ha hb hc] at h'
  linarith

end Shannon.Axial.Trit
