module

public import Shannon.CrossPrice

@[expose] public section

/-!
# Incidences of a two-exception word with a binary word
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

open scoped Fin.CommRing

/-- The upper axes of a two-exception word. -/
def support (x : Word ι) := Finset.univ.filter (x · ≠ 0)

def rank (x : Word ι) := (ones x).card+2

lemma supp (h : twice x) : (support x).card = rank x := by
  obtain ⟨i,k,n,p⟩ := h
  have e : support x = insert i (insert k (ones x)) := by
    ext t
    simp only [support,ones,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    rw [← or_assoc,← p]
    exact (show ∀ a : Fin 3, a ≠ 0 ↔ a=2 ∨ a=1 by decide) _
  have xi := (p i).mpr (.inl rfl)
  have xk := (p k).mpr (.inr rfl)
  rw [e,Finset.card_insert_of_notMem (by simp [ones,xi,n]),
    Finset.card_insert_of_notMem (by simp [ones,xk])]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma pad_twice (h : twice x) (j : ℕ) : twice (pad j x) := by
  obtain ⟨i,k,n,p⟩ := h
  exact ⟨Sum.inl i,Sum.inl k,by simpa using n,by intro b; cases b <;> simp [pad,p]⟩

lemma up_rank (h : twice x) (j : ℕ) :
    Module.finrank F (chart j x).2 = j+3+rank x := by
  rw [chart,flag,coordinate_rank]
  change (support (pad j x)).card = _
  rw [supp (pad_twice h j), rank, pad_rank, rank, Nat.add_assoc]

omit [DecidableEq ι] in
lemma contained (h : ones y ⊆ support x) (j : ℕ) : (chart j y).1 ≤ (chart j x).2 := by
  have val (t : ι) (e : y t = 1) : x t ≠ 0 := (Finset.mem_filter.mp (h (by simp [ones,e]))).2
  intro v hv i hi
  apply hv
  intro c
  apply hi
  cases i with
  | inl k => simp [pad,val k (by simpa [pad,ones] using c)]
  | inr k => simp [pad]

omit [DecidableEq ι] in
lemma same (h : ones z = support x) (j : ℕ) : (chart j z).1 = (chart j x).2 := by
  have val (t : ι) : z t = 1 ↔ x t ≠ 0 := by
    simpa [ones,support] using (Finset.ext_iff.mp h t)
  change coordinate (ones (pad j z)) = coordinate (support (pad j x))
  congr 1
  ext i
  cases i <;> simp [ones,pad,support,val]

lemma ends (hx : twice x) (hy : binary y) (hz : binary z) (e : (words ι).H x y z)
    (he : res x = res y) : (down y).val = rank x ∧ ones y ⊆ support x := by
  obtain ⟨i,k,n,p⟩ := hx
  have xi := (p i).mpr (.inl rfl)
  have xk := (p k).mpr (.inr rfl)
  have agree (t : ι) (hi : t ≠ i) (hk : t ≠ k) : x t = y t :=
    no_two _ _ _ (e t) ((p t).not.mpr (by tauto)) (hy t) (hz t)
  let s := (Finset.univ.erase i).erase k
  have r : ∑ a ∈ s, x a = ∑ a ∈ s, y a := by
    exact Finset.sum_congr rfl fun t ht =>
      agree t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Finset.mem_erase.mp ht).1
  have ki : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨n.symm,Finset.mem_univ _⟩
  unfold s at r
  rw [res,res,← Finset.add_sum_erase _ x (Finset.mem_univ i),
    ← Finset.add_sum_erase _ y (Finset.mem_univ i),← Finset.add_sum_erase _ x ki,
    ← Finset.add_sum_erase _ y ki,r,xi,xk,←add_assoc,←add_assoc] at he
  have key : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → 2+2=a+b →
      a=1 ∧ b=0 ∨ a=0 ∧ b=1 := by decide
  constructor
  · suffices h : ∃ t, x t = 2 ∧ ones y = insert t (ones x) by
      obtain ⟨t,et,u⟩ := h
      change (ones y).card+1 = _
      rw [u,Finset.card_insert_of_notMem (by simp [ones,et])]
      rfl
    rcases key _ _ (hy i) (hy k) (add_right_cancel he) with ⟨u,v⟩|⟨u,v⟩
    · refine ⟨i,xi,?_⟩
      ext t
      by_cases c : t=i
      · simp [c,ones,u]
      by_cases d : t=k
      · simp [d,ones,v,xk,n.symm]
      simp [ones,agree t c d,c]
    · refine ⟨k,xk,?_⟩
      ext t
      by_cases c : t=i
      · simp [c,ones,u,xi,n]
      by_cases d : t=k
      · simp [d,ones,v]
      simp [ones,agree t c d,d]
  intro t ht
  have y1 := (Finset.mem_filter.mp ht).2
  by_cases c : t=i
  · simp [c,support,xi]
  by_cases d : t=k
  · simp [d,support,xk]
  simp [support,agree t c d,y1]

lemma joint (hx : twice x) (hy : binary y) (hz : single z) (e : (words ι).H x y z)
    (he : res x = res y) : (down y).val = rank x ∧
    (ones y ⊆ support x ∨ (ones z = support x ∧ ones y ⊆ support z)) := by
  obtain ⟨i,k,n,p⟩ := hx
  obtain ⟨l,q⟩ := hz
  have xi := (p i).mpr (.inl rfl)
  have xk := (p k).mpr (.inr rfl)
  have zl := (q l).mpr rfl
  have xl : x l ≠ 2 := fun h => hy l ((show ∀ a b c : Fin 3, C3 a b c → a=2 → c=2 → b=2 by
      unfold C3; decide) _ _ _ (e l) h zl)
  have li : l ≠ i := fun h => xl (h.symm ▸ xi)
  have lk : l ≠ k := fun h => xl (h.symm ▸ xk)
  have agree (t : ι) (hi : t ≠ i) (hk : t ≠ k) (hl : t ≠ l) : x t = y t ∧ x t = z t :=
    ⟨no_two _ _ _ (e t) ((p t).not.mpr (by tauto)) (hy t) ((q t).not.mpr hl),
     no_two _ _ _ (rot (swap e) t) ((p t).not.mpr (by tauto)) ((q t).not.mpr hl) (hy t)⟩
  let s := ((Finset.univ.erase i).erase k).erase l
  have r : ∑ a ∈ s, x a = ∑ a ∈ s, y a := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨a,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨b,ht⟩ := Finset.mem_erase.mp ht
    exact (agree t (Finset.mem_erase.mp ht).1 b a).1
  have ki : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨n.symm,Finset.mem_univ _⟩
  have lm : l ∈ (Finset.univ.erase i).erase k :=
    Finset.mem_erase.mpr ⟨lk,Finset.mem_erase.mpr ⟨li,Finset.mem_univ _⟩⟩
  unfold s at r
  rw [res,res,← Finset.add_sum_erase _ x (Finset.mem_univ i),
    ← Finset.add_sum_erase _ y (Finset.mem_univ i),← Finset.add_sum_erase _ x ki,
    ← Finset.add_sum_erase _ y ki,← Finset.add_sum_erase _ x lm,← Finset.add_sum_erase _ y lm,
    r,xi,xk,←add_assoc,←add_assoc,←add_assoc,←add_assoc] at he
  have key : ∀ a b c d : Fin 3, a ≠ 2 → b ≠ 2 → d ≠ 2 → C3 c d 2 →
      2+2+c=a+b+d → a=0 ∧ b=0 ∧ c=0 ∧ d=1 ∨ a=1 ∧ b=1 ∧ c=1 ∧ d=0 := by
    unfold C3; decide
  rcases key _ _ _ _ (hy i) (hy k) (hy l) (zl ▸ e l) (add_right_cancel he) with
    ⟨u,v,h,d⟩|⟨u,v,h,d⟩
  · have ez (t : ι) (a : x t = 2) (b : y t = 0) : z t = 1 :=
      (show ∀ a b c : Fin 3, C3 a b c → a=2 → b=0 → c=1 by unfold C3; decide) _ _ _ (e t) a b
    have r : ones y = insert l (ones x) := by
      ext t
      by_cases a : t=i
      · simp [ones,a,xi,u,li.symm]
      by_cases b : t=k
      · simp [ones,b,xk,v,lk.symm]
      by_cases c : t=l
      · simp [ones,c,d]
      simp [ones,c,(agree t a b c).1]
    have w : ones z = support x := by
      ext t
      by_cases a : t=i
      · simp [ones,support,a,xi,ez i xi u]
      by_cases b : t=k
      · simp [ones,support,b,xk,ez k xk v]
      by_cases c : t=l
      · simp [ones,support,c,h,zl]
      simp [ones,support,(agree t a b c).2,show z t ≠ 0 ↔ z t = 1 from
        (show ∀ a : Fin 3, a ≠ 2 → (a ≠ 0 ↔ a=1) by decide) _ ((q t).not.mpr c)]
    refine ⟨?_,.inr ⟨w,?_⟩⟩
    · change (ones y).card+1 = _
      rw [r,Finset.card_insert_of_notMem (by simp [ones,h])]
      rfl
    rw [r]
    refine Finset.insert_subset (by simp [support,zl]) ?_
    intro t ht
    have xt := (Finset.mem_filter.mp ht).2
    have tz : z t = 1 := (Finset.mem_filter.mp (show t ∈ ones z by rw [w]; simp [support,xt])).2
    simp [support,tz]
  · have r : ones y = insert i (insert k ((ones x).erase l)) := by
      ext t
      by_cases a : t=i
      · simp [ones,a,u]
      by_cases b : t=k
      · simp [ones,b,v]
      by_cases c : t=l
      · simp [ones,c,d,li,lk]
      simp [ones,a,b,c,(agree t a b c).1]
    refine ⟨?_,.inl ?_⟩
    · change (ones y).card+1 = _
      rw [r,Finset.card_insert_of_notMem (by simp [ones,n,xi]),
        Finset.card_insert_of_notMem (by simp [ones,xk]),Finset.card_erase_of_mem (by simp [ones,h]),rank]
      have := Finset.card_pos.mpr (show (ones x).Nonempty from ⟨l,by simp [ones,h]⟩)
      omega
    rw [r]
    refine Finset.insert_subset (by simp [support,xi]) (Finset.insert_subset (by simp [support,xk]) ?_)
    intro t ht
    simp [support,(Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2]

end Shannon.Layer.Active.Chain.Cross
