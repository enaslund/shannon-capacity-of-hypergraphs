module

public import Shannon.ActiveReduction
public import Shannon.MarkedSlope
public import Shannon.OrderedTransfer

@[expose] public section

/-!
# Assigning and pricing marks on flags

A mark can meet two distinct vertices whose projected flags coincide.
Only their common lower space must be specified in advance. The system
retains the names of the vertices, even after a cut.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m t u r : Finset β} {w : β → ℝ} {V : Global T} {d : ℕ}

def Around (G : Model β) (i j k : β) : Prop :=
  G.H i j k ∨ G.H j k i ∨ G.H k i j

structure Marked (d : ℕ) (G : Model β) (L : β → Flag E) (s m : Finset β) : Prop where
  flags : System d G L s
  dis : ∀ ⦃i⦄, i ∈ s → i ∈ m → False
  dim : ∀ ⦃i⦄, i ∈ m → Module.finrank F (L i).1 = d
  pair : ∀ ⦃i j k⦄, i ∈ m → j ∈ s ∪ m → k ∈ s ∪ m → Around G i j k →
    (i = j ∧ j = k) ∨ (j ∈ s ∧ k ∈ s ∧ (L i).1 = (L j).1 ∧ L j = L k)

lemma Marked.cut (h : Marked (d + 1) G L s m) (a : Form E) :
    Marked d G (fun i => Active.cut a (L i))
      (keep L s (fun X => hit a X.1)) (keep L m (fun X => hit a X.1)) := by
  refine ⟨h.flags.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2),
    fun _ hi hj => h.dis (kept.mp hi).1 (kept.mp hj).1,
    fun _ hi => rank_cut (kept.mp hi).2 (h.dim (kept.mp hi).1), ?_⟩
  have mem {i} (hi : i ∈ keep L s (fun X => hit a X.1) ∪ keep L m (fun X => hit a X.1)) :
      i ∈ s ∪ m ∧ hit a (L i).1 := by
    simp only [Finset.mem_union, kept] at hi ⊢
    exact hi.elim (fun p => ⟨.inl p.1, p.2⟩) (fun p => ⟨.inr p.1, p.2⟩)
  intro i j k hi hj hk e
  obtain ⟨hj, aj⟩ := mem hj
  obtain ⟨hk, ak⟩ := mem hk
  exact (h.pair (kept.mp hi).1 hj hk e).imp_right fun ⟨j', k', eq, f⟩ =>
    ⟨kept.mpr ⟨j', aj⟩, kept.mpr ⟨k', ak⟩, congrArg (· ⊓ a.ker) eq, congrArg (Active.cut a) f⟩

lemma Marked.free (h : Marked d G L s m) (hw : ∀ i, 0 ≤ w i) (hr : r ⊆ m) :
    ∑ i ∈ r, w i ≤ cost V G w r := by
  rw [← Finset.sum_coe_sort]
  apply Layer.free V (block G r) (fun i => w i.val) (fun _ => hw _)
  intro i j k e
  rcases h.pair (hr i.property) (Finset.mem_union_right _ (hr j.property))
      (Finset.mem_union_right _ (hr k.property)) (.inl e) with ⟨a, b⟩ | p
  · exact ⟨Subtype.ext a, Subtype.ext b⟩
  · exact (h.dis p.1 (hr j.property)).elim

end Shannon.Layer.Active

/-!
## The signed placement of marks

On a coordinate ray the two matched flags have a single positive label
in common. A mark with full image is copied into both high parts.
-/

namespace Shannon.Layer.Active
open Tensor Target Flags

open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m : Finset β} {d : ℕ}

def Ray (a b : Form E) (X : Flag E) : Prop :=
  (hit a X.1 ∧ ¬hit b X.1) ∨ (hit b X.1 ∧ ¬hit a X.1)

def Full (a b : Form E) (X : Flag E) : Prop :=
  hit a X.1 ∧ hit b (X.1 ⊓ a.ker)

def gate (a b : Form E) (i : Fin 3) : Flag E → Prop :=
  ![Ray a b, Full a b, Full b a] i

variable {X Y : Flag E} {a b : Form E} {χ : Space E → Prop} {i j k : Fin 3}

omit [Finite E] in
lemma gate.active (h : gate a b i X) : hit (a + b) X.1 := by
  have pos {c d : Form E} (p : Full c d X) : hit (c + d) X.1 :=
    Arm.active (χ := fun _ => True) (X := (X.1, X.1)) (.inl p) le_rfl
  have ray {c d : Form E} (hc : hit c X.1) (hd : ¬hit d X.1) : hit (c + d) X.1 := by
    obtain ⟨x, hx, e⟩ := hit_iff.mp hc
    exact hit_iff.mpr ⟨x, hx, by rw [LinearMap.add_apply, e, miss hd hx, add_zero]⟩
  fin_cases i
  · rcases (show Ray a b X from h) with ⟨p, q⟩ | ⟨p, q⟩
    · exact ray p q
    · rw [add_comm]; exact ray p q
  · exact pos h
  · rw [add_comm]; exact pos h

omit [Finite E] in
lemma gate.noCore (h : gate a b i X) (e : X.1 = Y.1) (g : Core a b Y) : False :=
  (add_miss g.1 g.2.1) (e ▸ h.active)

omit [Finite E] in
lemma Ray.exclusive (h : Ray a b X) (xy : X.1 = Y.1) (hy : Y.1 ≤ Y.2) (g : Arm a b χ Y)
    (q : Arm b a χ Y) : False := by
  unfold Ray at h
  rw [xy] at h
  rcases g with g | g <;> rcases q with q | q
  · exact h.elim (fun w => w.2 q.1) (fun w => w.2 g.1)
  · exact q.1 (g.2.mono inf_le_left)
  · exact g.1 (q.2.mono inf_le_left)
  · exact g.1 (q.2.1.mono hy)

omit [Finite E] in
lemma gate.pair (h : gate a b i X) (xy : X.1 = Y.1) (hy : Y.1 ≤ Y.2)
    (p : Read a b χ j Y) (q : Read a b χ k Y) : Ak 2 i j k := by
  have jp : j ≠ 0 := by rintro rfl; exact h.noCore xy p
  have kp : k ≠ 0 := by rintro rfl; exact h.noCore xy q
  by_cases hi : i = 0
  · subst i
    have u : Ray a b X := h
    refine .inr (.inr (.inl ⟨rfl, ?_⟩))
    fin_cases j
    · exact (jp rfl).elim
    · fin_cases k
      · exact (kp rfl).elim
      · rfl
      · exact (u.exclusive (χ := χ) xy hy p q).elim
    · fin_cases k
      · exact (kp rfl).elim
      · exact (u.exclusive (χ := χ) xy hy q p).elim
      · rfl
  · exact .inr (.inl ⟨hi, jp, kp⟩)

omit [Finite E] in
lemma gate.diag (h : gate a b i X) (p : gate a b j X) (q : gate a b k X) :
    Ak 2 i j k := by
  have miss' {c d : Form E} (r : Ray c d X) (f : Full c d X) : False :=
    r.elim (fun u => u.2 (f.2.mono inf_le_left)) (fun u => u.2 f.1)
  have zero {l : Fin 3} (r : Ray a b X) (f : gate a b l X) : l = 0 := by
    fin_cases l
    · rfl
    · exact (miss' r f).elim
    · exact (miss' (c := b) (d := a) (Or.symm r) f).elim
  by_cases hi : i = 0
  · subst i; exact .inl ⟨(zero h p).symm, (zero h p).trans (zero h q).symm⟩
  exact .inr (.inl ⟨hi, by rintro rfl; exact hi (zero p h), by rintro rfl; exact hi (zero q h)⟩)

def placed (L : β → Flag E) (s m : Finset β) (a b : Form E) (χ : Space E → Prop)
    (i : Fin 3) := keep L s (part a b χ i) ∪ keep L m (gate a b i)

lemma Marked.project (h : Marked d G L s m) {x y z : β}
    (hx : x ∈ placed L s m a b χ i) (hy : y ∈ placed L s m a b χ j)
    (hz : z ∈ placed L s m a b χ k) (e : G.H x y z) : Ak 2 i j k := by
  have status {x i} (hx : x ∈ placed L s m a b χ i) :
      (x ∈ s ∧ Read a b χ i (L x)) ∨ (x ∈ m ∧ gate a b i (L x)) :=
    (Finset.mem_union.mp hx).imp (fun p => ⟨(kept.mp p).1, (kept.mp p).2.1⟩) kept.mp
  have mem {x i} (hx : x ∈ placed L s m a b χ i) : x ∈ s ∪ m :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _) hx
  have mark {x y z i j k} (mx : x ∈ m) (p : gate a b i (L x))
      (hy : y ∈ placed L s m a b χ j) (hz : z ∈ placed L s m a b χ k)
      (g : Around G x y z) : Ak 2 i j k := by
    rcases h.pair mx (mem hy) (mem hz) g with ⟨rfl, rfl⟩ | ⟨sy, sz, xy, yz⟩
    · exact p.diag ((status hy).resolve_left fun w => h.dis w.1 mx).2
        ((status hz).resolve_left fun w => h.dis w.1 mx).2
    · have r := ((status hy).resolve_right fun w => h.dis sy w.1).2
      have q := ((status hz).resolve_right fun w => h.dis sz w.1).2
      rw [← yz] at q
      exact p.pair xy (h.flags.dims sy).1 r q
  have rot : ∀ i j k : Fin 3, Ak 2 i j k → Ak 2 j k i := by unfold Ak; decide
  rcases status hx with ⟨sx, p⟩ | ⟨mx, p⟩
  case inr => exact mark mx p hy hz (.inl e)
  rcases status hy with ⟨sy, q⟩ | ⟨my, q⟩
  case inr => exact rot _ _ _ (rot _ _ _ (mark my q hz hx (.inr (.inr e))))
  rcases status hz with ⟨sz, r'⟩ | ⟨mz, r'⟩
  case inr => exact rot _ _ _ (mark mz r' hx hy (.inr (.inl e)))
  rcases h.flags.edges sx sy sz e with ⟨rfl, rfl⟩ | g | g
  · exact diagonal p q r'
  · exact Active.project g (h.flags.dims sx).1 (h.flags.dims sy).1 (h.flags.dims sz).1 p q r'
  · have swap : ∀ i j k : Fin 3, Ak 2 i k j → Ak 2 i j k := by unfold Ak; decide
    exact swap _ _ _ (Active.project g (h.flags.dims sx).1 (h.flags.dims sz).1
      (h.flags.dims sy).1 p r' q)

end Shannon.Layer.Active

/-!
## The price of a mark

A mark contributes to the center when exactly one of the two rows
hits its lower space. The center is free of crossings between marks
and flags. Averaging the resulting price gives the increment used in
the return step.
-/

namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators

variable {T : Graph}

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {d : ℕ}

variable (V : Global T) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m : Finset β) (a b : Form E) (χ : Space E → Prop)

def selected := keep L s (active a) ∪ keep L m (fun X => hit a X.1)
def highPiece := keep L s (High a b) ∪ keep L m (Full a b)

def inGate (X : Flag E) : Prop := ∃ i, gate a b i X

variable {G w L s m}

lemma Marked.centerPrice (h : Marked d G L s m) (hw : ∀ i, 0 ≤ w i) (g : Symm G) :
    (∑ i ∈ keep L s (Active.center a b χ id), w i) + (∑ i ∈ keep L m (Ray a b), w i) ≤
      cost V G w (placed L s m a b χ 0) := by
  refine (add_le_add (centerValue V a b χ id h.flags hw)
    (h.free (V := V) hw (subset _ _ _))).trans (sum_cost V hw ?_ Finset.subset_union_right g ?_ ?_)
  · refine Finset.Subset.trans ?_ Finset.subset_union_left
    intro i hi
    obtain ⟨hi, r, t⟩ := kept.mp hi
    exact kept.mpr ⟨hi, r, fun _ => t⟩
  · intro i j k hi hj hk e
    rcases h.pair (kept.mp hk).1 (Finset.mem_union_left _ (kept.mp hi).1)
        (Finset.mem_union_left _ (kept.mp hj).1) (.inr (.inl e)) with ⟨rfl, _⟩ | ⟨_, _, eq, _⟩
    · exact h.dis (kept.mp hi).1 (kept.mp hk).1
    exact gate.noCore (i := 0) (a := a) (b := b) (kept.mp hk).2 eq (kept.mp hi).2.1
  · intro i j k hi hj hk e
    rcases h.pair (kept.mp hi).1 (Finset.mem_union_right _ (kept.mp hj).1)
        (Finset.mem_union_left _ (kept.mp hk).1) (.inl e) with ⟨_, rfl⟩ | ⟨hj', _⟩
    · exact h.dis (kept.mp hk).1 (kept.mp hj).1
    exact h.dis hj' (kept.mp hj).1

variable {γ : Type} [Fintype γ] [Nonempty γ]

lemma Marked.ray_average (h : Marked (d + 1) G L s m) (w : β → ℝ) :
    let x : ℝ := 1 / 2 ^ (d + 1)
    𝔼 a, 𝔼 b, 𝔼 _c : γ, ∑ i ∈ keep L m (Ray a b), w i =
      2 * x * (1 - x) * (∑ i ∈ m, w i) := by
  intro x
  apply mass_three w L m (fun a b (_ : γ) => Ray a b)
  intro i hi
  have eq (a b : Form E) :
      ind (Ray a b (L i)) = ind (hit a (L i).1) * ind (¬hit b (L i).1) +
        ind (¬hit a (L i).1) * ind (hit b (L i).1) := by
    by_cases ha : hit a (L i).1 <;> by_cases hb : hit b (L i).1 <;> simp [ind, Ray, ha, hb]
  simp_rw [Fintype.expect_const, eq, Finset.expect_add_distrib, ← Fintype.expect_mul_expect,
    prob_hit (h.dim hi), prob_miss (h.dim hi)]
  unfold x
  ring

open Axial

lemma ray_profit (V : Global cap) {x t p : ℝ}
    (he : x = 1 / 2 ^ (d + 1)) (hd : d = 0 → t ≤ 3 * (p * x ^ 2 / 2))
    (hx : 0 < x) (hx' : x ≤ 1 / 2) (hp : 0 < p) (hp' : p ≤ 1) (ht : x / 4 ≤ t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let j := a * (p * x ^ 2 / 2) + b * (2 * x * (1 - x))
    let k := a * t + b * ((1 - x) * (1 - 2 * x) * markRate V d)
    a * A V (p * x ^ 2 / 2) t t + b * ((1 - x) * markRate V (d + 1)) ≤ A V j k k := by
  have hx₁ : 0 < 1 - x := by linarith
  have hx₂ : 0 ≤ 1 - 2 * x := by linarith
  have hr : 0 ≤ markRate V d := (mark_bounds V d).1
  have ht' : 0 < t := by linarith
  have h : p * x ^ 2 / 2 * ((1 - x) * (1 - 2 * x) * markRate V d) ≤ t * (2 * x * (1 - x)) := by
    calc
      _ ≤ 1 * x ^ 2 / 2 * ((1 - x) * 1 * 1) := by
        gcongr
        · linarith
        · exact (mark_bounds V d).2
      _ = x / 4 * (2 * x * (1 - x)) := by ring
      _ ≤ _ := by gcongr
  have e := signed_increment V (by positivity) ht' hd ha hb (by positivity) (by positivity) h
  rw [show centerRate V d * (2 * x * (1 - x)) + (1 - x) * (1 - 2 * x) * markRate V d =
    (1 - x) * markRate V (d + 1) by rw [markRate, ← he]; ring] at e
  exact e

end Shannon.Layer.Active
