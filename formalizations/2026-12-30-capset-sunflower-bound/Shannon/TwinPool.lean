module

public import Shannon.TwinWords

@[expose] public section

/-!
# Summing the two activation tests along the chain
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {a : Fin 3} {A : Rows (Ambient ι j)} {l : Slot ι}

def mix (a b c : ℝ) := 1/2*a + 1/4*b + 1/4*c

lemma mix_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ mix a b c := by
  unfold mix; positivity

omit [Finite E] in
lemma pass (d : ℕ) (h : d ≤ 1) (A : Rows E) (X : Flag E) :
    markOne d A X → allowed A X := by
  interval_cases d
  · exact Or.inl
  · exact Or.inr

omit [Finite E] in
lemma pass_two (A : Rows E) (X : Flag E) : markTwo A X → allowed A X :=
  fun h => Or.inl h.1

variable (V : Global cap) (w' : Word ι → ℝ)

def reward (a : Fin 3) (A : Rows (Ambient ι j)) (n : ℕ) :=
  mix (cost V (words ι) w' (group a A n (flagOne 0) (markOne 0)))
    (cost V (words ι) w' (group a A n (flagOne 1) (markOne 1)))
    (cost V (words ι) w' (group a A n flagTwo markTwo))

lemma reward_le (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) (n : ℕ) :
    reward V w' a A n ≤
      cost V (words ι) w' (window a A n) - cost V (words ι) w' (window a A (n+1)) := by
  refine le_sub_iff_add_le'.mpr (Tags.nested V ⟨fun p => rot p,fun p => swap p⟩ hw
    disjoint disjoint ?_ ?_ ?_ ?_)
  · exact crossing ((suffix.unite (fits pass_two (fun _ _ h => h.2))).unite
      (fits (pass 1 le_rfl) (fun _ _ h => h)))
      (fits (pass 0 (by decide)) (fun _ _ h => h)) (.inr ⟨rfl,rfl⟩)
  · exact crossing (suffix.unite (fits pass_two (fun _ _ h => h.1)))
      (fits (pass 1 le_rfl) (fun _ _ h => h)) (.inl ⟨rfl,rfl⟩)
  · exact crossing (suffix.unite (fits pass_two (fun _ _ h => h.1)))
      (fits pass_two (fun _ _ h => h.2)) (.inl ⟨rfl,rfl⟩)
  · exact Finset.union_subset (Finset.union_subset (Finset.union_subset roll
      (incl pass_two)) (incl (pass 1 le_rfl))) (incl (pass 0 (by decide)))

lemma sum_reward (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) :
    ∑ l : Slot ι, reward V w' a A l.val ≤ cost V (words ι) w' (window a A 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => reward V w' a A i)]
  refine (Finset.sum_le_sum fun i _ => reward_le V w' hw a A i).trans ?_
  rw [Finset.sum_range_sub' (fun i => cost V (words ι) w' (window a A i))]
  exact sub_le_self _ (cost_nonneg _ _ _ _)

def idleSide (a : Fin 3) (A : Rows (Ambient ι j)) :=
  (byRes binary a).filter fun x => ¬ pick allowed (down x).val A (chart j x)

lemma idles : x ∈ idleSide a A ↔ binary x ∧ res x = a ∧ ¬ pick allowed (down x).val A (chart j x) := by
  simp [idleSide,byRes,and_assoc]

lemma excluded (hx : x ∈ idleSide a A) (hy : y ∈ idleSide a A)
    (hz : z ∈ window a A 0) (e : (words ι).H x y z) : False := by
  obtain ⟨bx,rx,fx⟩ := idles.mp hx
  obtain ⟨by',ry,_⟩ := idles.mp hy
  rcases (win.mp hz).2 with p|⟨bz,_,p⟩
  · exact no_mixed bx by' p.1 e (rx.trans ry.symm)
  obtain ⟨rfl,rfl⟩ := binary_diag bx by' bz e
  exact fx p

lemma idle_cost (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) :
    ∑ i ∈ idleSide a A, w' i ≤ cost V (words ι) w' (idleSide a A) := by
  rw [← Finset.sum_coe_sort]
  apply Layer.free V (block (words ι) _) (fun i => w' i.val) (fun _ => hw _)
  intro i k l e
  obtain ⟨p,q⟩ := binary_diag (idles.mp i.property).1 (idles.mp k.property).1
    (idles.mp l.property).1 e
  exact ⟨Subtype.ext p,Subtype.ext q⟩

def pool (a : Fin 3) (A : Rows (Ambient ι j)) : Fin 2 → ℝ :=
  ![∑ l : Slot ι, reward V w' a A l.val,∑ i ∈ idleSide a A, w' i]

lemma pool_nonneg (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) (i : Fin 2) :
    0 ≤ pool V w' a A i := by
  fin_cases i
  · change 0 ≤ ∑ l : Slot ι, reward V w' a A l.val
    exact Finset.sum_nonneg fun _ _ => mix_pos (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)
      (cost_nonneg _ _ _ _)
  · exact Finset.sum_nonneg fun i _ => hw i

lemma pool_price (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) :
    ordered.price V (pool V w' a A) ≤
      cost V (words ι) w' (Finset.univ.filter fun x => res x = a) := by
  let f : Fin 2 → Finset (Word ι) := ![window a A 0,idleSide a A]
  apply quotient V _ _ ordered _ f _ hw
  · intro i x hx
    apply Finset.mem_filter.mpr ∘ And.intro (Finset.mem_univ _)
    fin_cases i
    · exact (win.mp (show x ∈ window a A 0 from hx)).1
    · exact (idles.mp (show x ∈ idleSide a A from hx)).2.1
  · intro i k l x y z hx hy hz e
    change S2 i k l
    fin_cases i <;> fin_cases k <;> fin_cases l <;> try (unfold S2; decide)
    · exact (excluded hy hz hx (rot e)).elim
    · exact (excluded hz hx hy (rot (rot e))).elim
    · exact (excluded hx hy hz e).elim
  · intro i
    fin_cases i
    · exact sum_reward V w' hw a A
    · exact idle_cost V w' hw a A

end Shannon.Layer.Active.Chain.Twin
