module

public import Shannon.CrossColumns
public import Shannon.CrossRows

@[expose] public section

/-!
# Agreement of the two insertion tests on overlapping supports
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


variable {E : Type} [AddCommGroup E] [Module F E] {A : Rows E} {X Y : Flag E}

def firm (r : ℕ) (A : Rows E) (X : Flag E) := qualify r A X ∧ qualify r A (upper X)

lemma firm.first (p : firm (r+1) A X) :
    hit (A 0) X.1 ∧ firm r (next A) (cut (A 0) X) := ⟨p.1.1,p.1.2,p.2.2⟩

lemma firm.last (p : firm 0 A X) (h : X.1 ≤ X.2) :
    (¬hit (A 0) X.2 ∧ hit (A 1) X.1) ∨ (hit (A 0) X.1 ∧ ¬hit (A 1) X.2) := by
  rcases (show Twin.one (A 0) (A 1) X from p.1) with b|b
  · exact .inl ⟨((show Twin.one _ _ _ from p.2).resolve_right
      (fun z => z.2 (b.2.mono h))).1,b.2⟩
  exact .inr ⟨b.1,((show Twin.one _ _ _ from p.2).resolve_left
      (fun z => z.1 (b.1.mono h))).2⟩

lemma firm.join (p : firm r A X) (q : firm r A Y)
    (h : X.1 ≤ X.2) (l : Y.1 ≤ Y.2) (u : X.1 ≤ Y.2) :
    shadow r A (X.2 ⊔ Y.2,X.2 ⊔ Y.2) := by
  induction r generalizing X Y A with
  | zero =>
    rw [shadow]
    rcases p.last h with p|p
    · exact .inl (show ¬hit (A 0) (X.2 ⊔ Y.2) from fun c =>
        c (sup_le (miss p.1) (miss ((q.last l).resolve_right fun t => t.2 (p.2.mono u)).1)))
    exact .inr (show ¬hit (A 1) (X.2 ⊔ Y.2) from fun c =>
      c (sup_le (miss p.2) (miss ((q.last l).resolve_left fun t => t.1 (p.1.mono u)).2)))
  | succ r ih =>
    let W := (X.2 ⊔ Y.2,X.2 ⊔ Y.2)
    have below : Below W X (X.1,Y.2) := ⟨rfl,rfl,h,u⟩
    have t := (below.cut p.first.1).span
    rw [shadow]
    exact (ih p.first.2 q.first.2 (inf_le_inf_right _ h) (inf_le_inf_right _ l)
      (inf_le_inf_right _ u)).down t.ge

variable [Finite E]

lemma firm.zero (h : X.1 ≤ X.2) (d : Module.finrank F X.1 = 5) (e : Module.finrank F X.2 = 7)
    (hn : 1 < n) :
    (𝔼 A : Draw E n, ind (firm 0 (read A) X)) = 31/2048 := by
  let L (a b : Form E) := ind (Twin.one a b X ∧ Twin.one a b (upper X))
  have eq (a b : Form E) :
      L a b = ind (¬hit a X.2) * ind (hit b X.1) + ind (hit a X.1) * ind (¬hit b X.2) := by
    rw [← ind_and,← ind_and]
    have ha : hit a X.1 → hit a X.2 := fun p => p.mono h
    have hb : hit b X.1 → hit b X.2 := fun p => p.mono h
    unfold L Twin.one upper
    dsimp
    by_cases pa : hit a X.1 <;> by_cases pb : hit b X.1 <;>
      by_cases qa : hit a X.2 <;> by_cases qb : hit b X.2 <;> simp_all [ind]
  refine (mean_two hn L).trans ?_
  simp_rw [eq,Finset.expect_add_distrib,← Fintype.expect_mul_expect,prob_hit d,prob_miss e]
  norm_num

lemma firm.chance (h : X.1 ≤ X.2) (d : Module.finrank F X.1 = 5+r)
    (e : Module.finrank F X.2 = 7+r) (hn : r+1 < n) :
    (𝔼 A : Draw E n, ind (firm r (read A) X)) =
      31/2048 * (if r=0 then 1 else product 6 (r-1)) := by
  induction r generalizing n X with
  | zero => simpa using firm.zero h d e hn
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => ind (firm (r+1) A X))]
    have eq (a : Form E) :
        (𝔼 B : Draw E n, ind (firm (r+1) (prepend a (read B)) X)) =
        ind (hit a X.1)*(31/2048 * (if r=0 then 1 else product 6 (r-1))) := by
      change (𝔼 B : Draw E n, ind ((hit a X.1 ∧ qualify r (read B) (cut a X)) ∧
        hit a X.2 ∧ qualify r (read B) (upper (cut a X)))) = _
      by_cases ha : hit a X.1
      · simp only [ha,ha.mono h,true_and]
        have v := ih (X := cut a X) (inf_le_inf_right _ h) (rank_cut ha d)
          (rank_cut (ha.mono h) e) (by omega : r+1 < n)
        rw [show ind True = 1 by simp [ind],one_mul]
        exact v
      · simp [ind,ha]
    simp_rw [eq,← Finset.expect_mul,prob_hit d]
    cases r with
    | zero => norm_num [product,dyad]
    | succ r =>
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,product]
      rw [show 6+r+1 = 5+(r+1)+1 by omega]
      unfold dyad
      ring

lemma firm.prob (h : X.1 ≤ X.2) (d : Module.finrank F X.1 = 5+r)
    (e : Module.finrank F X.2 = 7+r) (hn : r+1 < n) :
    961/65536 ≤ 𝔼 A : Draw E n, ind (firm r (read A) X) := by
  rw [firm.chance h d e hn]
  have lo : (31:ℝ)/32 ≤ if r=0 then (1:ℝ) else product 6 (r-1) := by
    split
    · norm_num
    have a := product_lower 6 (r-1)
    rw [show dyad 6 = 1/64 from by norm_num [dyad]] at a
    linarith only [a,dyad_pos (6+(r-1))]
  linarith only [lo]

end Shannon.Layer.Active.Chain.Cross
