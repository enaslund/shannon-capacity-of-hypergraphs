module

public import Shannon.ReturnValue
public import Shannon.ReturnWord

@[expose] public section

/-!
# The initial bound on returning flags

Color the full flags at the final cut, keeping track of the
returning letter. The four-letter calculation from `ReturnWord`
then gives the initial estimate for the induction in `Bound.reduce`.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m t : Finset β} {w : β → ℝ} {V : Global cap} {n : ℕ}

variable {x : β → Prop} {f : β → E} {r : Form E} {c : ℝ} {γ : Type} [Fintype γ] [Nonempty γ]
  {χ : γ → Space E → Prop}

def color (t : Finset β) (x : β → Prop) (f : β → E) (a : Form E) (i : β) : Fin 4 :=
  if i ∈ t then 3 else if x i then (if a (f i) = 0 then 0 else 1) else 2

def cells (L : β → Flag E) (s t : Finset β) (a : Form E) :=
  keep L s (active a) ∪ keep L t (front a)

def Proper (i j k : Fin 4) : Prop := Leaf.pattern i j k ∧ ¬(i = j ∧ j = k)

lemma Pack.paint (h : Pack 0 G L s m t x f r) {i j k : β} {a : Form E}
    (hi : i ∈ cells L s t a) (hj : j ∈ cells L s t a)
    (hk : k ∈ cells L s t a) (e : G.H i j k) :
    (i = j ∧ j = k) ∨ Proper (color t x f a i) (color t x f a j) (color t x f a k) := by
  have neg {i} (p : i ∈ s) : i ∉ t := Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ p)
  have mem : cells L s t a ⊆ s ∪ m ∪ t :=
    Finset.union_subset_union ((subset _ _ _).trans Finset.subset_union_left) (subset _ _ _)
  have active' {i} (p : i ∈ cells L s t a) (si : i ∈ s) : hit a (L i).2 :=
    (kept.mp ((Finset.mem_union.mp p).resolve_right fun q => neg si (kept.mp q).1)).2
  have paint {i j k} (hi : i ∈ keep L t (front a)) (hj : j ∈ cells L s t a)
      (hk : k ∈ cells L s t a) (l : Link L s t x f r i j k) :
      Proper (color t x f a i) (color t x f a j) (color t x f a k) := by
    obtain ⟨hi, p⟩ := kept.mp hi
    cases l with
    | xx sj sk xj xk _ _ b n =>
      have eq := h.base.flags.dims sj
      have z := flat eq.1 eq.2.1 eq.2.2 (active' hj sj)
        (by rw [eq.bottom]; exact fun q => q bot_le)
      have ne : a (f j) ≠ a (f k) := by
        intro g
        apply n
        rw [← z]
        exact Submodule.mem_inf.mpr ⟨b, by rw [LinearMap.mem_ker, map_add, g, double]⟩
      simp only [color, ite_eq_left hi, ite_eq_right (neg sj), ite_eq_right (neg sk),
        ite_eq_left xj, ite_eq_left xk]
      exact (show ∀ v w : F, v ≠ w → Proper 3 (if v = 0 then 0 else 1)
        (if w = 0 then 0 else 1) by unfold Proper; decide) _ _ ne
    | xz sj sk _ _ b =>
      exact (b.zero (h.base.flags.dims sj) (h.dim hi) (h.live hi) p
        (active' hj sj) (active' hk sk)).elim
    | tz tj sk zk =>
      simp only [color, ite_eq_left hi, ite_eq_left tj, ite_eq_right (neg sk), ite_eq_right zk]
      unfold Proper; decide
    | tm _ sk tk =>
      exact ((Finset.mem_union.mp hk).elim (fun q => sk (kept.mp q).1)
        (fun q => tk (kept.mp q).1)).elim
  have rot : ∀ i j k, Proper i j k → Proper j k i := by unfold Proper; decide
  have test {i j k} (hi : i ∈ keep L t (front a)) (hj : j ∈ cells L s t a)
      (hk : k ∈ cells L s t a) (e : G.H i j k) :
      (i = j ∧ j = k) ∨ Proper (color t x f a i) (color t x f a j) (color t x f a k) := by
    rcases h.edge (kept.mp hi).1 (mem hj) (mem hk) e with p | p | p
    · exact .inl p
    · exact .inr (paint hi hj hk p)
    · exact .inr ((show ∀ i j k, Proper i k j → Proper i j k by
        unfold Proper; decide) _ _ _ (paint hi hk hj p))
  rcases Finset.mem_union.mp hi with di | di
  case inr => exact test di hj hk e
  rcases Finset.mem_union.mp hj with dj | dj
  case inr =>
    exact (test dj hk hi (h.symm.rot e)).imp (fun w => ⟨(w.1.trans w.2).symm, w.1⟩)
      (fun w => rot _ _ _ (rot _ _ _ w))
  rcases Finset.mem_union.mp hk with dk | dk
  case inr =>
    exact (test dk hi hj (h.symm.rot (h.symm.rot e))).imp
      (fun w => ⟨w.2, (w.1.trans w.2).symm⟩) (rot _ _ _)
  have no {i j k : β} (di : i ∈ keep L s (active a)) (dj : j ∈ keep L s (active a))
      (dk : k ∈ keep L s (active a)) (p : Edge (L i) (L j) (L k)) : False := by
    obtain ⟨di, pi⟩ := kept.mp di
    obtain ⟨dj, pj⟩ := kept.mp dj
    obtain ⟨_, pk⟩ := kept.mp dk
    obtain ⟨u, v, w, t, ui, uj, uk⟩ := common_zero (h.base.flags.dims di) (h.base.flags.dims dj) p
    unfold active at pi pj pk
    rw [ui] at pi
    rw [uj] at pj
    rw [uk] at pk
    exact no_common t (fun g => g bot_le) pi pj pk
  exact .inl ((h.base.flags.edges (kept.mp di).1 (kept.mp dj).1 (kept.mp dk).1 e).resolve_right
    (fun p => p.elim (no di dj dk) (no di dk dj)))

/-! ## A mean price at rank zero -/

lemma Pack.leaf (h : Pack 0 G L s m t x f r) (hw : ∀ i, 0 ≤ w i) (hl : Leaf.Line V c)
    (a : Form E) :
    (∑ i ∈ keep L s (active a), w i) + c * (∑ i ∈ keep L t (front a), w i) ≤
      cost V G w (total L s m t a) := by
  let A := keep L s (active a)
  let B := keep L t (front a)
  let D := cells L s t a
  let p := color t x f a
  let u (j : Fin 4) := D.filter fun i => p i = j
  let v (j : Fin 4) := ∑ i ∈ u j, w i
  have hv (j) : 0 ≤ v j := Finset.sum_nonneg fun _ _ => hw _
  have price : Leaf.alphabet.price V v ≤ cost V G w D := by
    apply quotient V _ _ _ D u v hw (fun _ => Finset.filter_subset _ _)
    · intro i j k b y z hb hy hz e
      obtain ⟨hb', rfl⟩ := Finset.mem_filter.mp hb
      obtain ⟨hy', rfl⟩ := Finset.mem_filter.mp hy
      obtain ⟨hz', rfl⟩ := Finset.mem_filter.mp hz
      rcases h.paint hb' hy' hz' e with ⟨rfl, rfl⟩ | e
      · exact Leaf.alphabet.diag _
      · exact e.1
    · intro j
      unfold v
      rw [← Finset.sum_coe_sort]
      apply Layer.free V (block G _) (fun i => w i.val) (fun _ => hw _)
      intro i k l e
      obtain ⟨hi, pi⟩ := Finset.mem_filter.mp i.property
      obtain ⟨hk, pk⟩ := Finset.mem_filter.mp k.property
      obtain ⟨hl, pl⟩ := Finset.mem_filter.mp l.property
      rcases h.paint hi hk hl e with ⟨b, d⟩ | e'
      · exact ⟨Subtype.ext b, Subtype.ext d⟩
      exact (e'.2 ⟨pi.trans pk.symm, pk.trans pl.symm⟩).elim
  have dis : Disjoint A B :=
    h.dis.mono ((subset _ _ _).trans Finset.subset_union_left) (subset _ _ _)
  have sum : ∑ j, v j = (∑ i ∈ A, w i) + ∑ i ∈ B, w i := by
    unfold v u
    rw [Finset.sum_fiberwise]
    exact Finset.sum_union dis
  have e : u 3 = B := by
    ext i
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hp⟩
      rcases Finset.mem_union.mp hi with q | q
      · have ni := Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp q).1)
        simp only [p, color, ite_eq_right ni] at hp
        split at hp <;> first | contradiction | split at hp <;> contradiction
      exact q
    · exact fun hi => ⟨Finset.mem_union_right _ hi, by simp [p, color, (kept.mp hi).1]⟩
  have last : v 3 = ∑ i ∈ B, w i := by unfold v; rw [e]
  have first : v 0 + v 1 + v 2 = ∑ i ∈ A, w i := by
    simp [Fin.sum_univ_succ] at sum
    linarith only [last, sum]
  have q := hl _ _ _ _ (hv 0) (hv 1) (hv 2) (hv 3)
  rw [show ![v 0, v 1, v 2, v 3] = v by funext j; fin_cases j <;> rfl, first, last] at q
  exact q.trans (price.trans (cost_mono _ _ _
    (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _))))

lemma Bound.initial (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (hl : Leaf.Line V c) : Bound E n V 0 (1 / 2) (c / 2) := by
  intro β G L s m t x f r w h _ hw
  refine le_trans ?_ (mean_le fun a => h.leaf hw hl a)
  rw [Finset.expect_add_distrib, ← Finset.mul_expect,
    mass_mean w L s active (fun _ hi => prob_hit (h.base.flags.dims hi).2.2),
    mass_mean w L t front (fun _ hi => prob_hit (h.dim hi))]
  exact le_of_eq (by ring)

end Shannon.Layer.Active.Return
