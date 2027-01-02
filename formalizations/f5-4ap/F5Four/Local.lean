module

public import F5Four.Plane

/-!
# Two-site recovery

Each of the two opposite pairs uses one common shift. List the
allowed marks for each role, then group pairs by the two third
differences and the difference of the two opposite sums. Within
each group we use the plane tests to rule out failures of recovery.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four

def chi (t a : F) : F := if t = 0 ∨ t^2 = a^2 then 1 else -1

def phase (m : Mode) : F := if m.val < 3 then 1 else -1

/-- Allowed scalars and modes for marking the entry t with other entry v.
Restricting a shift to two sites containing its mark preserves permission. -/
def options (t v : F) : List (F × Mode) :=
  if t = 0 then [(1, 0), (2, 0), (3, 0), (4, 0)]
  else if v = 0 then [(t, 1), (3*t, 2), (t, 3), (3*t, 4), (2*t, 5)]
  else if v = t ∨ v = 3*t then [(t, 1)]
  else if v = 2*t then [(3*t, 2)] else []

def localKey (t v a : F) (m : Mode) := a * phase m * chi t a * chi v a

/-- The two sequential input requirements, followed by equality of tags. -/
def Aligned (a b c d : F) (eqs : Prop) : Prop :=
  a^2 = c^2 ∧ b^2 = d^2 ∧ (a^2 = b^2 → a = c ∧ b = d ∧ (a = b → eqs))

instance (a b c d : F) (e : Prop) [Decidable e] : Decidable (Aligned a b c d e) := by
  unfold Aligned
  infer_instance

namespace Local

structure Mark where
  key : F
  u : F
  v : F
  i : Mode
  j : Mode

def atLeft (t v : F) (z : F × Mode) : Mark :=
  ⟨localKey t v z.1 z.2, t+z.1, v, z.2, 0⟩

def atRight (t v : F) (z : F × Mode) : Mark :=
  ⟨localKey t v z.1 z.2, t, v+z.1, 0, z.2⟩

def marks (t v : F) : List Mark :=
  (options t v).map (atLeft t v) ++ (options v t).map (atRight t v)

structure Opp where
  t : F
  v : F
  a : Mark
  c : Mark

def pairs : List Opp :=
  scalars.flatMap fun t => scalars.flatMap fun v =>
    (marks t v).flatMap fun a => (marks t v).map fun c => ⟨t, v, a, c⟩

lemma mem {t v : F} {a c : Mark} (ha : a ∈ marks t v) (hc : c ∈ marks t v) :
    Opp.mk t v a c ∈ pairs :=
  List.mem_flatMap.mpr ⟨t, mem_scalars _, List.mem_flatMap.mpr ⟨v, mem_scalars _,
    List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩⟩

def Agree (a b c d : F) : Prop := a = b ∧ a = c ∧ a = d

instance (a b c d : F) : Decidable (Agree a b c d) := by unfold Agree; infer_instance

def Result (a b c d : Mark) :=
  Aligned a.key b.key c.key d.key (Agree a.u b.u c.u d.u ∧ Agree a.v b.v c.v d.v)

instance (a b c d : Mark) : Decidable (Result a b c d) := by unfold Result; infer_instance

def du (x : Opp) := x.c.u - x.a.u
def dv (x : Opp) := x.c.v - x.a.v
def dg (x : Opp) := x.a.u + x.c.u - x.a.v - x.c.v

def matchPair (x y : Opp) : Bool :=
  let r := -2 * gap x.a.u y.a.u x.c.u y.c.u
  decide (Result x.a y.a x.c y.c) ||
    !possible x.t y.t r x.a.i y.a.i x.c.i y.c.i ||
    !possible x.v y.v r x.a.j y.a.j x.c.j y.c.j

abbrev Check := List Opp → List Opp → Bool

def group (f g : Opp → F) (test : Check) : Check := fun l r =>
  scalars.all fun k => test (l.filter fun x => f x == k) (r.filter fun y => g y == k)

def tables : Check :=
  group du (fun y => 3 * du y) <|
    group dv (fun y => 3 * dv y) <|
      group dg dg fun l r => l.all fun x => r.all (matchPair x)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked : tables pairs pairs = true := by decide +kernel

private lemma grouped {f g : Opp → F} {test : Check} {l r : List Opp} {x y : Opp}
    (h : group f g test l r) (a : x ∈ l) (b : y ∈ r) (e : f x = g y) :
    ∃ l' r', test l' r' ∧ x ∈ l' ∧ y ∈ r' :=
  ⟨_, _, List.all_eq_true.mp h _ (mem_scalars (g y)),
    List.mem_filter.mpr ⟨a, beq_iff_eq.mpr e⟩, List.mem_filter.mpr ⟨b, beq_self_eq_true _⟩⟩

theorem recover {s t u v : F} {a b c d : Mark}
    (ha : a ∈ marks s t) (hb : b ∈ marks u v) (hc : c ∈ marks s t) (hd : d ∈ marks u v)
    (eu : third a.u b.u c.u d.u = 0) (ev : third a.v b.v c.v d.v = 0)
    (eg : gap a.u b.u c.u d.u = gap a.v b.v c.v d.v)
    (pu : possible s u (-2 * gap a.u b.u c.u d.u) a.i b.i c.i d.i)
    (pv : possible t v (-2 * gap a.u b.u c.u d.u) a.j b.j c.j d.j) :
    Result a b c d := by
  have e (i j k l : F) (h : third i j k l = 0) : k - i = 3 * (l - j) := by
    rw [third, add_eq_zero_iff_eq_neg] at h
    rw [h]; ring
  obtain ⟨_, _, h, x, y⟩ := grouped checked (mem ha hc) (mem hb hd) (e _ _ _ _ eu)
  obtain ⟨_, _, h, x, y⟩ := grouped h x y (e _ _ _ _ ev)
  obtain ⟨_, _, h, x, y⟩ := grouped h x y (by
    simp only [dg]
    unfold gap at eg
    linear_combination eg)
  have z := List.all_eq_true.mp (List.all_eq_true.mp h _ x) _ y
  simpa [matchPair, -neg_mul, pu, pv] using z

end Local
end Shannon.Four
