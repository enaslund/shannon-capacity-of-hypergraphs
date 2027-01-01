module

public import Shannon.ReturnPack

@[expose] public section

/-!
# A second chance for flags missed by the first cut

Fix two rows a and r. A flag can join the cut on a, or on r if
a misses the upper space. If a hits only the upper space but r
hits the lower one, the flag returns. A flag missed by both rows
waits for another test. We classify the weak triples that can
meet a returning flag.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {L : β → Flag E} {s : Finset β} {d : ℕ}

variable {a r : Form E} {X : Flag E}

def Fresh (a r : Form E) (X : Flag E) : Prop :=
  ¬ hit a X.1 ∧ hit a X.2 ∧ hit r X.1

def joins (a r : Form E) (X : Flag E) : Prop :=
  front a X ∨ (missed a X ∧ front r X)

def pending (a r : Form E) (X : Flag E) : Prop := missed a X ∧ missed r X

def readout (a r : Form E) (X : Flag E) :=
  if front a X then cut a X else if missed a X then cut r X else X

def choose (a : Form E) (X : Flag E) : E :=
  if h : front a X then (hit_iff.mp h).choose else 0

omit [Finite E] in
lemma chosen (h : front a X) : choose a X ∈ X.1 ∧ a (choose a X) = 1 := by
  rw [choose, dite_eq_left h]
  exact (hit_iff.mp h).choose_spec

omit [Finite E] in
lemma Fresh.out (r' : Fresh a r X) : readout a r X = X :=
  (ite_eq_right (show ¬front a X from r'.1)).trans (ite_eq_right fun p => p r'.2.1)

omit [Finite E] in
lemma full (r : Form E) (h : front a X) : readout a r X = cut a X := ite_eq_left h

omit [Finite E] in
lemma blank (r : Form E) (inc : X.1 ≤ X.2) (h : missed a X) : readout a r X = cut r X :=
  (ite_eq_right (show ¬ front a X from fun g => h ((show hit a X.1 from g).mono inc))).trans
    (ite_eq_left h)

omit [Finite E] in
lemma Fresh.separate (h : Fresh a r X) : ¬joins a r X :=
  fun j => j.elim h.1 fun p => p.1 h.2.1

omit [Finite E] in
lemma comm (T : Space E) (x y : E) :
    adjoin (adjoin T x) y = adjoin (adjoin T y) x := by
  unfold adjoin; rw [sup_right_comm]

omit [Finite E] in
lemma pair_join (T : Space E) (x y : E) :
    adjoin (adjoin T x) y = adjoin T x ⊔ adjoin T y := by
  exact le_antisymm (adjoin_le le_sup_left (Submodule.mem_sup_right (here _ _)))
    (sup_le (le_adjoin _ _) (sup_le (le_sup_left.trans le_sup_left) le_sup_right))

omit [Finite E] in
lemma together (T : Space E) (x y : E) (h : ¬hit a T) (hx : a x = 1) (hy : a y = 0) :
    adjoin (adjoin T x) y ⊓ a.ker = adjoin T y := by
  rw [comm, cut_one (fun g => g (adjoin_le (miss h) hy)) hx]

lemma distinct {N : Space E} {y z : E} (dy : Dims (d + 1) (pair N y z))
    (h : ¬hit a N) (ez : a z = 1)
    {u v : E} (hu : u ∈ adjoin N y) (au : a u = 1)
    (hv : v ∈ adjoin N z) (av : a v = 1) :
    u + v ∈ (cut a (pair N y z)).2 ∧ u + v ∉ (cut a (pair N y z)).1 := by
  have l := dy.2.1
  have t := dy.2.2
  simp only [pair] at l t
  have uv : a (u + v) = 0 := by rw [map_add, au, av, double]
  refine ⟨Submodule.mem_inf.mpr ⟨?_, uv⟩, ?_⟩
  · simp only [pair, pair_join]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hv)
  intro e
  have vn : v ∈ adjoin N y := by
    have f : u + v ∈ adjoin N y := e.1
    simpa only [← add_assoc, double, zero_add] using Submodule.add_mem _ hu f
  have z' : z ∈ adjoin N y := by
    have eq : v + z ∈ N := by
      rw [← cut_one h ez]
      exact Submodule.mem_inf.mpr ⟨Submodule.add_mem _ hv (here N z), by
        simp only [LinearMap.mem_ker, map_add, av, ez, double]⟩
    simpa only [← add_assoc, double, zero_add] using
      Submodule.add_mem _ vn (le_adjoin N y eq)
  have eq := congrArg (fun W : Space E => Module.finrank F W)
    (le_antisymm (adjoin_le le_rfl z') (le_adjoin _ _))
  have e := t.symm.trans (eq.trans l)
  omega

/-! ## The three possible crossings through a return -/

variable {i j k : β} {Y Z : Flag E}

def accepts (a r : Form E) (X : Flag E) := joins a r X ∨ Fresh a r X ∨ pending a r X

inductive Cross (a r : Form E) (X Y Z : Flag E) : Prop
  | xx (sy : front a Y) (sz : front a Z)
    (lo : (cut a Y).1 = (cut a Z).1) (up : (cut a Z).2 = X.1)
    (fy : choose a Y + choose a Z ∈ (cut a Y).2)
    (fz : choose a Y + choose a Z ∉ (cut a Y).1)
  | xz (sy : front a Y) (sz : missed a Z ∧ front r Z)
    (side : Side r X.1 (cut a Y) (cut r Z))
  | tz (ty : Fresh a r Y) (sz : missed a Z ∧ front r Z)
    (same : Y.1 = X.1) (floor : (cut r Z).1 = X.1 ⊓ r.ker)

omit [Finite E] in
lemma Cross.status (p : Cross a r X Y Z) : (joins a r Y ∨ Fresh a r Y) ∧ joins a r Z := by
  cases p with
  | xx y z => exact ⟨.inl (.inl y), .inl z⟩
  | xz y z => exact ⟨.inl (.inl y), .inr z⟩
  | tz y z => exact ⟨.inr y, .inr z⟩

omit [Finite E] in
lemma accepts.meets (p : accepts a r X) (u : X.1 ≤ X.2)
    (g : missed a X) (h : hit r X.2) : front r X := by
  rcases p with (p | p) | p | p
  · exact (g ((show hit a X.1 from p).mono u)).elim
  · exact p.2
  · exact (g p.2.1).elim
  · exact (p.2 h).elim

lemma classify (p : Fresh a r X) (dy : Dims (d + 1) Y) (dz : Dims (d + 1) Z)
    (az : accepts a r Z) (e : Edge X Y Z) : Cross a r X Y Z ∨ Cross a r X Z Y := by
  rcases e with ⟨N, x, y, z, s, rfl, rfl, rfl⟩ | ⟨N, x, y, z, rfl, rfl, rfl⟩
  · have ha : ¬hit a N := p.1
    have hr : hit r N := p.2.2
    have ax := (hit_adjoin ha).mp p.2.1
    by_cases hy : hit a (adjoin N y)
    · have hz : ¬hit a (adjoin N z) := no_common s ha p.2.1 hy
      exact .inl (.tz ⟨ha, hy, hr⟩ ⟨hz, hr⟩ rfl rfl)
    have t := congrArg a s
    rw [map_add, map_add, ax, show a y = 0 from miss hy (here N y), add_zero, map_zero] at t
    have hz := (hit_adjoin ha).mpr (show a z = 1 from add_left_cancel (t.trans (double _).symm))
    exact .inr (.tz ⟨ha, hz, hr⟩ ⟨hy, hr⟩ rfl rfl)
  have hx : ¬hit a (adjoin N x) := p.1
  have h : ¬hit a N := fun v => hx (v.mono (le_adjoin _ _))
  have ex : a x = 0 := miss hx (here _ _)
  have ey : a y = 1 := (hit_adjoin hx).mp p.2.1
  have fy : front a (pair N y z) := (hit_adjoin h).mpr ey
  by_cases fz : front a (pair N z x)
  · have ez := (hit_adjoin h).mp fz
    obtain ⟨g, b⟩ := distinct dy h ez (chosen fy).1 (chosen fy).2 (chosen fz).1 (chosen fz).2
    exact .inl (.xx fy fz ((cut_one h ey).trans (cut_one h ez).symm)
      (together N z x h ez ex) g b)
  have ez : a z = 0 := miss (show ¬hit a (adjoin N z) from fz) (here _ _)
  have gz : missed a (pair N z x) := fun u => u (adjoin_le
    (adjoin_le (miss h) ez) ex)
  have inc : (pair N x y).1 ≤ (pair N z x).2 := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have rz := az.meets dz.1 gz (p.2.2.mono inc)
  refine .inl (.xz fy ⟨gz, rz⟩ ?_)
  have m : (cut a (pair N y z)).2 = adjoin N z := together N y z h ey ez
  refine ⟨(cut_one h ey).le.trans (le_adjoin _ _), ?_, ?_, ?_⟩
  · rw [m]; exact rz
  · rw [m]; rfl
  · rw [m]
    exact congrArg (· ⊓ r.ker) (pair_join N z x)

def after (a r : Form E) (L : β → Flag E) (i : β) := readout a r (L i)
def kind (a : Form E) (L : β → Flag E) (i : β) := front a (L i)
def affine (a : Form E) (L : β → Flag E) (i : β) := choose a (L i)

omit [Finite E] in
lemma Cross.link (p : Cross a r (L i) (L j) (L k)) (hi : Fresh a r (L i)) (sj : j ∈ s)
    (sk : k ∈ s) (dk : (L k).1 ≤ (L k).2) :
    Link (after a r L) (keep L s (joins a r)) (keep L s (Fresh a r))
      (kind a L) (affine a L) r i j k := by
  cases p with
  | xx y z lo up fy fz =>
    refine .xx (kept.mpr ⟨sj, .inl y⟩) (kept.mpr ⟨sk, .inl z⟩) y z ?_ ?_ ?_ ?_
    all_goals simp only [after, affine, full r y, full r z, hi.out]; assumption
  | xz y z p =>
    refine .xz (kept.mpr ⟨sj, .inl y⟩) (kept.mpr ⟨sk, .inr z⟩) y
      (fun q => z.1 ((show hit a (L k).1 from q).mono dk)) ?_
    simp only [after, full r y, blank r dk z.1, hi.out]
    exact p
  | tz y z eq u =>
    refine .tz (kept.mpr ⟨sj, y⟩) (kept.mpr ⟨sk, .inr z⟩)
      (fun q => z.1 ((show hit a (L k).1 from q).mono dk)) ?_ ?_
    · simp only [after, y.out, hi.out]; exact eq
    · simp only [after, blank r dk z.1, hi.out]; exact u

end Shannon.Layer.Active.Return
