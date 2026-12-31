module

public import Shannon.RankSelection
public import Shannon.OrderedTransfer

@[expose] public section

/-!
# Centers and leaves of the one-tip graph

The letters in order are A, B, Z, T. The two proper readings are ABT
and ZZT. Keep words with at most one T. A point records the center
obtained by changing T to Z and the set of *unchanged* Z positions.
Thus each center has at most one leaf of a given class.

At equal charge a reading meeting more than one star has two or
three leaves of one class D. In the two-leaf case the third point
belongs to a star with Z set D.
-/

noncomputable section
namespace Shannon.Layer.Crown
open Tensor Target Active.Selection
open scoped Classical Fin.CommRing
set_option backward.isDefEq.respectTransparency false

def test (a b c : Fin 4) : Bool :=
  let l := [a,b,c]
  (a == b && b == c) || (3 ∈ l && ((0 ∈ l && 1 ∈ l) || l.count 2 == 2))

def tip : Model (Fin 4) := ⟨fun a b c => test a b c,by decide⟩

abbrev Point (ι : Type) := Word ι × Finset ι

variable {ι : Type} [Fintype ι] [DecidableEq ι] {c : Word ι} {D : Finset ι}
  {x y z : Point ι}

def level (c : Word ι) := Finset.univ.filter (fun i => c i = 2)
def masks (c : Word ι) := (level c).image (fun i => (level c).erase i)
def Valid (x : Point ι) := x.2 = level x.1 ∨ x.2 ∈ masks x.1

omit [DecidableEq ι] in
@[simp] lemma atLevel {i : ι} : i ∈ level c ↔ c i = 2 := by simp [level]

lemma small (d : D ∈ masks c) : D ⊂ level c := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp d
  exact Finset.erase_ssubset hi

lemma marked (d : D ∈ masks c) : ∃ i, ∀ j, j ∈ level c ∧ j ∉ D ↔ j = i := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp d
  refine ⟨i,fun j => ?_⟩
  by_cases e : j = i
  · subst j; simp [hi]
  · simp [e]

lemma count (c : Word ι) : (masks c).card = (level c).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  have h : i ∉ (level c).erase j := by rw [← show (level c).erase i = (level c).erase j from eq]; exact Finset.notMem_erase _ _
  by_contra e
  exact h (Finset.mem_erase.mpr ⟨e,hi⟩)

omit [Fintype ι] in
def encode (x : Point ι) (i : ι) : Fin 4 :=
  if x.1 i = 0 then 0 else if x.1 i = 1 then 1 else if i ∈ x.2 then 2 else 3

def board (ι : Type) [DecidableEq ι] : Model (Point ι) :=
  ⟨fun x y z => ∀ i, test (encode x i) (encode y i) (encode z i),fun _ _ => tip.diag _⟩

omit [Fintype ι] in
lemma symm : Symm (board ι) := by
  exact ⟨fun h i => (show ∀ a b c, test a b c → test b c a by decide) _ _ _ (h i),
    fun h i => (show ∀ a b c, test a b c → test b a c by decide) _ _ _ (h i)⟩

private def collapse : Fin 4 → Fin 3 := ![0,1,2,2]

omit [Fintype ι] in
private lemma recover (x : Point ι) (i : ι) : collapse (encode x i) = x.1 i := by
  unfold encode
  generalize x.1 i = a
  fin_cases a <;> simp [collapse]
  split <;> rfl

lemma zpos (h : Valid x) (i : ι) : encode x i = 2 ↔ i ∈ x.2 := by
  have s : x.2 ⊆ level x.1 := h.elim (fun e => e.subset) (fun d => (small d).1)
  by_cases p : i ∈ x.2
  · simp [encode,p,atLevel.mp (s p)]
  · simp [encode,p]; split_ifs <;> decide

lemma tpos (i : ι) : encode x i = 3 ↔ i ∈ level x.1 ∧ i ∉ x.2 := by
  rw [atLevel,encode]
  generalize x.1 i = a
  fin_cases a <;> by_cases p : i ∈ x.2 <;> simp [p]

omit [Fintype ι] in
lemma center_line (e : (board ι).H x y z) : (words ι).H x.1 y.1 z.1 := by
  intro i
  rw [← recover x i,← recover y i,← recover z i]
  exact (show ∀ a b c, test a b c → C3 (collapse a) (collapse b) (collapse c)
    by unfold C3; decide) _ _ _ (e i)

lemma repeat_leaf (hy : Valid y) (p : x.2 ∈ masks x.1)
    (e : (board ι).H x x y) : y = x := by
  obtain ⟨i,hi⟩ := marked p
  have t := (tpos i).mpr ((hi i).mpr rfl)
  have ty := e i
  rw [t] at ty
  have uy := (show ∀ a, test 3 3 a → a = 3 by decide) _ ty
  have q := (tpos i).mp uy
  have g : y.2 ∈ masks y.1 := hy.resolve_left fun d => q.2 (d.symm ▸ q.1)
  obtain ⟨j,hj⟩ := marked g
  obtain rfl := (hj i).mp q
  have eq : y.1 = x.1 := funext fun a =>
    (show ∀ a b, C3 a a b → b = a by unfold C3; decide) _ _ (center_line e a)
  refine Prod.ext eq (Finset.ext fun a => ?_)
  have sx := (small p).1
  have sy := (small g).1
  have ax := hi a
  have ay := hj a
  rw [eq] at ay sy
  grind only [→ Finset.mem_of_subset]

private lemma common (hx : Valid x) (e : (board ι).H x y z)
    (hd : ∀ i, i ∈ D ↔ x.1 i = 2 ∧ y.1 i = 2 ∧ z.1 i = 2) :
    level x.1 = D ∨ (x.2 = D ∧ D ∈ masks x.1) := by
  have dx : D ⊆ level x.1 := fun i h => atLevel.mpr ((hd i).mp h).1
  have xd : x.2 ⊆ D := by
    intro i h
    have t := e i
    rw [(zpos hx i).mpr h] at t
    have b := (show ∀ b c, test 2 b c → collapse b = 2 ∧ collapse c = 2 by decide) _ _ t
    rw [recover,recover] at b
    exact (hd i).mpr ⟨by rw [← recover x i,(zpos hx i).mpr h]; rfl,b⟩
  rcases hx with h|h
  · exact .inl (Finset.Subset.antisymm (h ▸ xd) dx)
  · by_cases p : x.2 = D
    · exact .inr ⟨p,p ▸ h⟩
    left
    obtain ⟨i,hi⟩ := marked h
    have ii : i ∈ D := by
      by_contra u
      exact p (Finset.Subset.antisymm xd (fun j d => by
        by_contra g
        exact u (((hi j).mp ⟨dx d,g⟩) ▸ d)))
    apply Finset.Subset.antisymm _ dx
    intro j hj
    by_cases u : j ∈ x.2
    · exact xd u
    · rwa [(hi j).mp ⟨hj,u⟩]

private lemma atMostOne (hz : Valid z) (e : (board ι).H x y z)
    (eq : res x.1 = res y.1) (dx : level x.1 = D) (dy : level y.1 = D)
    (hd : ∀ i, i ∈ D ↔ x.1 i = 2 ∧ y.1 i = 2 ∧ z.1 i = 2) : x.1 = y.1 := by
  have check (i) (h : x.1 i ≠ y.1 i) : i ∈ level z.1 ∧ i ∉ z.2 := by
    have a : x.1 i ≠ 2 := by
      intro p
      have q := (hd i).mp (dx ▸ atLevel.mpr p)
      exact h (p.trans q.2.1.symm)
    have b : y.1 i ≠ 2 := by
      intro p
      have q := (hd i).mp (dy ▸ atLevel.mpr p)
      exact h (q.1.trans p.symm)
    have u := (show ∀ a b c, C3 a b c → a ≠ b → a ≠ 2 → b ≠ 2 → c = 2
        by unfold C3; decide) _ _ _ (center_line e i) h a b
    refine ⟨atLevel.mpr u,fun p => ?_⟩
    have w := e i
    rw [(zpos hz i).mpr p] at w
    exact a ((recover x i).symm.trans
      ((show ∀ a b, test a b 2 → collapse a = 2 by decide) _ _ w))
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have t := check i hi
  have l := hz.resolve_left (fun p => t.2 (p.symm ▸ t.1))
  obtain ⟨j,hj⟩ := marked l
  obtain rfl := (hj i).mp t
  have rest : ∑ k ∈ Finset.univ.erase i, x.1 k = ∑ k ∈ Finset.univ.erase i, y.1 k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    by_contra h
    exact (Finset.mem_erase.mp hk).1 ((hj k).mp (check k h))
  unfold res at eq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ y.1 (Finset.mem_univ i),rest] at eq
  exact hi (add_left_cancel eq)

def Leaf (x : Point ι) (D : Finset ι) := x.2 = D ∧ D ∈ masks x.1

set_option maxHeartbeats 800000 in
theorem classify (hx : Valid x) (hy : Valid y) (hz : Valid z)
    (e : (board ι).H x y z) (ex : res x.1 = res y.1) (ey : res y.1 = res z.1) :
    (x.1 = y.1 ∧ y.1 = z.1) ∨
    ∃ D, (Leaf x D ∧ Leaf y D ∧ Leaf z D) ∨
      (level x.1 = D ∧ Leaf y D ∧ Leaf z D) ∨
      (level y.1 = D ∧ Leaf z D ∧ Leaf x D) ∨
      (level z.1 = D ∧ Leaf x D ∧ Leaf y D) := by
  let d := level x.1 ∩ level y.1 ∩ level z.1
  have dx (i) : i ∈ d ↔ x.1 i = 2 ∧ y.1 i = 2 ∧ z.1 i = 2 := by simp [d]
  have dy (i) : i ∈ d ↔ y.1 i = 2 ∧ z.1 i = 2 ∧ x.1 i = 2 := by rw [dx]; tauto
  have dz (i) : i ∈ d ↔ z.1 i = 2 ∧ x.1 i = 2 ∧ y.1 i = 2 := by rw [dx]; tauto
  have e' := symm.rot e
  have e'' := symm.rot e'
  by_cases h : x.1 = y.1
  · left
    refine ⟨h,funext fun i => ?_⟩
    have f := center_line e i
    rw [h] at f
    exact (show ∀ a b, C3 a a b → a = b by unfold C3; decide) _ _ f
  have neq (a b c : Word ι) (l : (words ι).H a b c) (n : a ≠ b) : b ≠ c := by
    rintro rfl
    exact n (funext fun i => (show ∀ a b, C3 a b b → a = b by unfold C3; decide) _ _ (l i))
  have h' := neq _ _ _ (center_line e) h
  have h'' := neq _ _ _ (center_line e') h'
  have ax := common hx e dx
  have ay := common hy e' dy
  have az := common hz e'' dz
  have p := fun a b => h (atMostOne hz e ex a b dx)
  have q := fun a b => h' (atMostOne hx e' ey a b dy)
  have r := fun a b => h'' (atMostOne hy e'' (ex.trans ey).symm a b dz)
  refine .inr ⟨d,?_⟩
  rcases ax with a|a
  · exact .inr (.inl ⟨a,ay.resolve_left (p a),az.resolve_left (fun g => r g a)⟩)
  rcases ay with b|b
  · exact .inr (.inr (.inl ⟨b,az.resolve_left (q b),a⟩))
  rcases az with c|c
  · exact .inr (.inr (.inr ⟨c,a,b⟩))
  · exact .inl ⟨a,b,c⟩


/-- Blank the positions shared by a class. -/
def reduce (D : Finset ι) (c : Word ι) : Word ι := fun i => if i ∈ D then 0 else c i

theorem chooseLeaves {s : Finset (Word ι)} {a : Fin 3} {w : Word ι → ℝ}
    (hw : ∀ c ∈ s, 0 ≤ w c) (hd : ∀ c ∈ s, D ∈ masks c) (hr : ∀ c ∈ s, res c = a) :
    available (words ι) w s (29296/100000) := by
  apply select (x := reduce D) (b := a - ∑ i, if i ∈ D then 2 else 0) hw
  · intro c hc
    obtain ⟨i,p⟩ := marked (hd c hc)
    refine ⟨i,fun j => ?_⟩
    rw [← p j,atLevel]
    by_cases e : j ∈ D <;> simp [reduce,e]
  · intro c hc d hd' e
    funext i
    by_cases p : i ∈ D
    · exact (atLevel.mp ((small (hd c hc)).1 p)).trans (atLevel.mp ((small (hd d hd')).1 p)).symm
    · simpa [reduce,p] using congrFun e i
  · intro c _ d _ f _ e i
    by_cases p : i ∈ D
    · simp only [reduce,ite_eq_left p]
      exact C3_diag _
    · simpa [reduce,p] using e i
  · intro c hc
    rw [eq_sub_iff_add_eq,← hr c hc,res,res,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases p : i ∈ D
    · simp [reduce,p,atLevel.mp ((small (hd c hc)).1 p)]
    · simp [reduce,p]

end Shannon.Layer.Crown
