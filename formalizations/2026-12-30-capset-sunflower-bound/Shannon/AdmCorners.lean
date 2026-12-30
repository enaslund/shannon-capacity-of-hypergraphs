module

public import Shannon.AdmTiles

@[expose] public section

/-!
# The four cells of even parity

The weak relation of the auxiliary graph is induced on 10, 01, 11, 22.
Interchanging its first two vertices and restricting to 0, 2, 3 give
useful ways to use a linear estimate on this graph.
-/

namespace Shannon.Adm

open Tensor Region

abbrev Sign := Fin 3
abbrev Corner := Fin 4

def cell : Corner → Sign × Sign := ![(1,0),(0,1),(1,1),(2,2)]
def evenRel (i j k : Corner) : Prop :=
  Ak 2 (cell i).1 (cell j).1 (cell k).1 ∧ Ak 2 (cell i).2 (cell j).2 (cell k).2

instance (i j k : Corner) : Decidable (evenRel i j k) := by
  unfold evenRel Ak
  infer_instance

def evenModel : Model Corner := ⟨evenRel,fun _ => ⟨Ak_diag 2 _, Ak_diag 2 _⟩⟩

noncomputable section
variable {Ω : Graph}

def K (V : Global Ω) (a b c d : ℝ) := evenModel.price V ![a,b,c,d]

theorem K_swap (V : Global Ω) (a b c d : ℝ) : K V a b c d = K V b a c d := by
  let s : Corner → Corner := ![1,0,2,3]
  have aux (a b : ℝ) : K V a b c d ≤ K V b a c d := by
    have he : ∀ i, ![b,a,c,d] (s i) = ![a,b,c,d] i := by
      intro i
      fin_cases i <;> rfl
    by_cases hw : ∃ i, 0 < ![a,b,c,d] i
    · have hu : ∃ i, 0 < ![b,a,c,d] i := by
        obtain ⟨i,h⟩ := hw
        exact ⟨s i,by rw [he]; exact h⟩
      rw [K,K,evenModel.eq V hw,evenModel.eq V hu]
      refine V.transport _ _ ⟨s,?_,fun i => congrArg Real.toNNReal (he i)⟩
      change ∀ i j k : Corner, evenRel (s i) (s j) (s k) → evenRel i j k
      unfold s
      decide
    · rw [K,Model.price,dite_eq_right hw]
      exact evenModel.nonneg V _
  exact le_antisymm (aux a b) (aux b a)

lemma K_face (V : Global Ω) {a b c : ℝ} (ha : 0 < a) :
    K V a 0 b c ≤ A V a b c := by
  let s : Corner → Sign := ![0,0,1,2]
  have e : ∀ i j k, i ≠ 1 → j ≠ 1 → k ≠ 1 →
      Ak 2 (s i) (s j) (s k) → evenRel i j k := by
    unfold s Ak
    decide
  have ne (i : {i // 0 < ![a,0,b,c] i}) : i.val ≠ 1 := by
    intro h
    have t := i.property
    rw [h] at t
    exact lt_irrefl (0:ℝ) t
  rw [A,Target.signed.eq V ⟨0,ha⟩]
  refine evenModel.of_active V _ (fun i => s i.val)
    (fun i j k => e _ _ _ (ne i) (ne j) (ne k)) ?_
  intro i
  have h := ne i
  rcases i with ⟨i,hi⟩
  change i ≠ 1 at h
  fin_cases i <;> first | rfl | exact (h rfl).elim

lemma A_binary (V : Global Ω) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A V y x 0 ≤ S V x y := by
  by_cases hw : ∃ i, 0 < ![x,y] i
  · let s : Sign → Fin 2 := ![1,0,0]
    have e : ∀ i j k, i ≠ 2 → j ≠ 2 → k ≠ 2 →
        S2 (s i) (s j) (s k) → Ak 2 i j k := by
      unfold s Ak S2
      decide
    have ne (i : {i // 0 < ![y,x,0] i}) : i.val ≠ 2 := by
      intro h
      have t := i.property
      rw [h] at t
      exact lt_irrefl (0:ℝ) t
    rw [S,Target.ordered.eq V hw]
    refine Target.signed.of_active V _ (fun i => s i.val)
      (fun i j k => e _ _ _ (ne i) (ne j) (ne k)) ?_
    intro i
    have h := ne i
    rcases i with ⟨i,hi⟩
    change i ≠ 2 at h
    fin_cases i <;> first | rfl | exact (h rfl).elim
  push Not at hw
  obtain rfl : 0 = x := hx.antisymm (hw 0)
  obtain rfl : 0 = y := hy.antisymm (hw 1)
  refine le_trans ?_ (Target.ordered.nonneg V ![0,0])
  apply (Target.signed.upper V (w := ![0,0,0]) ?_).trans
  · simp [Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num

variable {V : Global adm} {p : Tr ℝ}

lemma Lower.closed (h : Lower V p) (ha : 0 ≤ p.a) (hb : 0 ≤ p.b) (hc : 0 ≤ p.c)
    {a b c : ℝ} (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) (h₃ : 0 ≤ c) :
    p.a*a + p.b*b + p.c*c ≤ A V a b c := by
  apply le_of_forall_pos_le_add
  intro ε he
  let t := ε / 3
  have ht : 0 < t := by unfold t; positivity
  have hu : ∀ i, 0 ≤ ![a,b,c] i := by intro i; fin_cases i <;> assumption
  have hv : ∀ i, 0 ≤ ![t,t,t] i := by intro i; fin_cases i <;> exact ht.le
  have hh : A V (a+t) (b+t) (c+t) ≤ A V a b c + ε := by
    refine (Target.signed.combine V hu hv ?_).trans (add_le_add le_rfl
      ((Target.signed.upper V hv).trans ?_))
    · intro i
      fin_cases i <;> exact le_rfl
    · simp [Fin.sum_univ_succ,t]
      linarith
  linarith only [h _ _ _ (add_pos_of_nonneg_of_pos h₁ ht) (add_pos_of_nonneg_of_pos h₂ ht)
    (add_pos_of_nonneg_of_pos h₃ ht),hh,mul_nonneg ha ht.le,mul_nonneg hb ht.le,mul_nonneg hc ht.le]

lemma Lower.binary (h : Lower V p) (ha : 0 ≤ p.a) (hb : 0 ≤ p.b) (hc : 0 ≤ p.c)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : p.b*x + p.a*y ≤ S V x y := by
  simpa only [mul_zero,add_zero,add_comm] using
    (h.closed ha hb hc hy hx le_rfl).trans (A_binary V hx hy)

end
end Shannon.Adm
