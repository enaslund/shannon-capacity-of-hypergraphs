module

public import Shannon.CrossFirm

@[expose] public section

/-!
# The two possible shadows of an ordinary flag
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false


open Twin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {V : Global cap} {a : Fin 3} {j k n r : ℕ}


variable {A : Rows (Ambient ι j)}

def guarded (A : Rows (Ambient ι j)) (z : Word ι) :=
  shadow (up z).val A (upper (chart j z)) ∨ shadow ((up z).val+3) A (upper (chart j z))

omit [DecidableEq ι] in
lemma subspace (h : support x ⊆ support y) (j : ℕ) : (chart j x).2 ≤ (chart j y).2 := by
  intro v hv i hi
  apply hv
  intro c
  apply hi
  cases i with
  | inl i =>
    have p := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      by simpa [pad] using c⟩))).2
    simp [pad,p]
  | inr i => simp [pad]

omit [DecidableEq ι] in
lemma nested (j : ℕ) (x : Word ι) : (chart j x).1 ≤ (chart j x).2 := by
  exact contained (fun i hi => by simp [support,(Finset.mem_filter.mp hi).2]) j

omit [DecidableEq ι] in
lemma union (e : (words ι).H x y z) (j : ℕ) :
    (chart j z).2 ≤ (chart j x).2 ⊔ (chart j y).2 := by
  intro v hv
  let u : Ambient ι j := fun i => if pad j x i = 0 then 0 else v i
  have p : u ∈ (chart j x).2 := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hi
    simp [u,hi]
  refine Submodule.mem_sup.mpr ⟨u,p,v-u,?_,by abel⟩
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hi
  simp only [Pi.sub_apply,u]
  split
  next h =>
    have a : pad j z i = 0 := by
      cases i with
      | inl k =>
        simp only [pad] at h hi ⊢
        exact (show ∀ a b c : Fin 3, C3 a b c → a=0 → b=0 → c=0 by
          unfold C3; decide) _ _ _ (e k) h hi
      | inr k => simp [pad] at hi
    simp [hv i (by simp [a])]
  exact sub_self _

lemma double_pair (hx : twice x) (hy : twice y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) (f : res x = res z)
    (p : firm (rank x) A (chart j x)) (q : firm (rank y) A (chart j y))
    (le : rank y ≤ rank x) : guarded A z := by
  obtain ⟨u,v⟩ := cases_two hx hy hz h e f le
  have t : shadow (rank x) A (upper (chart j z)) := by
    rcases v with r|r
    · rw [r] at q
      rcases overlap hz h with a|a
      · exact (p.join q (nested _ _) (nested _ _) (contained a j)).down (union h j)
      exact (q.join p (nested _ _) (nested _ _) (contained a j)).down (union (swap h) j)
    exact p.2.missed.down ((union h j).trans (sup_le le_rfl (subspace r j)))
  rcases u with a|a
  · exact Or.inl (by rw [← a]; exact t)
  · exact Or.inr (by rw [← a]; exact t)

lemma one_pair (hx : twice x) (hy : binary y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) (f : res x = res z)
    (p : firm (rank x) A (chart j x)) {P : Test (Ambient ι j)}
    (pr : route P ((up z).val+2) A (chart j z)) : guarded A z := by
  rcases cases_one hx hy hz h e f with ⟨u,v⟩ | ⟨u,v⟩
  · right
    rw [← u]
    exact p.2.missed.down (subspace v j)
  left
  rw [← u] at pr ⊢
  exact p.2.neighbor (same v j).symm (nested _ _) pr

lemma guard_prob (p : single z)
    (h : Fintype.card ι+6 ≤ n) :
    (𝔼 A : Draw (Ambient ι 4) n, ind (guarded (read A) z)) ≤ 9/128 := by
  have dim : Module.finrank F (upper (chart 4 z)).1 = 8+(up z).val := by
    obtain ⟨i,hi⟩ := pad_single 4 p
    have d := (dims hi rfl).2.2
    rw [pad_rank] at d
    change Module.finrank F (flag (pad 4 z)).2 = _
    rw [flag_eq hi,d]
    simp only [up]
    omega
  have b := (up z).isLt
  have e := shadow.prob (X := upper (chart 4 z)) dim.ge (show (up z).val+1 < n by omega)
  have f := shadow.prob (X := upper (chart 4 z)) (r := (up z).val+3) (d := 5)
    (by omega) (show (up z).val+3+1 < n by omega)
  have t := add_le_add e f
  rw [← Finset.expect_add_distrib] at t
  refine (mean_le ?_).trans (t.trans (by norm_num))
  intro X
  unfold guarded ind
  split_ifs <;> norm_num; tauto

end Shannon.Layer.Active.Chain.Cross
