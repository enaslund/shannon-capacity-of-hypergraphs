module

public import F7.GraphData

/-!
# Propagating a zero-sum exclusion

A path ends with a single 1. A step multiplies the whole suffix, including
this terminal digit. At the free vertex we allow any nonempty word.
The closure check never reaches that vertex.
-/

@[expose] public section
namespace Shannon.Seven

inductive Path : ℕ → Word → Prop
  | stop (i) : Path i [1]
  | free {w : Word} (h : 0 < w.length) : Path 8 w
  | step {i : ℕ} {e : Edge} {w : Word} (he : e ∈ edges i) (h : Path e.j w) :
      Path i (e.a :: dil e.c w)

/-- Keep enough digits available for all comparisons at depths up to three. -/
def state (i : ℕ) : Set Word := {w | Path i w ∧ 4 ≤ w.length}

variable {i j k : ℕ} {x y z : Word}

theorem Path.pos (h : Path i x) : 0 < x.length := by
  cases h with
  | free h => exact h
  | _ => exact Nat.succ_pos _

theorem Path.one (h : Path i x) (hi : i ≠ 8) (hl : x.length = 1) : x = [1] := by
  cases h with
  | stop => rfl
  | free => contradiction
  | step _ h =>
    simp only [List.length_cons, dil_size] at hl
    have := h.pos
    omega

theorem Each.lengths {R : Weak F} (h : Each R x y z) :
    x.length = y.length ∧ y.length = z.length := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [Each]
  | cons a x ih =>
    cases y <;> cases z <;> simp only [Each, List.length_cons, Nat.succ.injEq] at *
    all_goals first | contradiction | exact ih h.2

theorem Path.split (h : Path i x) (hl : 1 < x.length) :
    ∃ e ∈ edges i, ∃ w, Path e.j w ∧ x = e.a :: dil e.c w := by
  cases h with
  | stop => exact (lt_irrefl _ hl).elim
  | step he h => exact ⟨_, he, _, h, rfl⟩
  | free =>
    cases x with
    | nil => contradiction
    | cons a w =>
      have all : ∀ a : F, (⟨a,1,8⟩ : Edge) ∈ edges 8 := by
        change ∀ a : Fin 7, (⟨a,1,8⟩ : Edge) ∈ edges 8
        decide
      exact ⟨_, all a, w, .free (Nat.lt_of_succ_lt_succ hl), by rw [dil_one]⟩

def goodStep (a b c : Edge) : Bool :=
  if a.a + b.a + c.a = 0 then
    decide (a.c ≠ 0 ∧ a.c = b.c ∧ a.c = c.c) && Q a.j b.j c.j
  else true

def closedAt (i j k : ℕ) : Bool :=
  decide (i ≠ 8 ∧ j ≠ 8 ∧ k ≠ 8) &&
  (edges i).all fun a => (edges j).all fun b => (edges k).all (goodStep a b)

set_option maxHeartbeats 6000000 in
private theorem closure :
    (List.range triples.length).all (fun i =>
      (partners i).all fun p => closedAt i p.1 p.2) = true := by
  decide +kernel

theorem Q.closed (h : Q i j k) : i ≠ 8 ∧ j ≠ 8 ∧ k ≠ 8 ∧
    ∀ a ∈ edges i, ∀ b ∈ edges j, ∀ c ∈ edges k, sum0 a.a b.a c.a →
      a.c ≠ 0 ∧ a.c = b.c ∧ a.c = c.c ∧ Q a.j b.j c.j := by
  have p : (j,k) ∈ partners i := List.contains_iff_mem.mp h
  have hi : i < triples.length := by
    by_contra! hb
    simp [partners, List.getElem?_eq_none hb] at p
  have t := List.all_eq_true.mp (List.all_eq_true.mp closure i
    (List.mem_range.mpr hi)) (j,k) p
  simp only [closedAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at t
  refine ⟨t.1.1, t.1.2.1, t.1.2.2, ?_⟩
  intro a ha b hb c hc e
  unfold sum0 at e
  simpa only [goodStep, ite_eq_left e, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    using t.2 a ha b hb c hc

/-- On an equal-length zero sum, strip the first digits and cancel their
common nonzero multiplier. The terminal equation 1+1+1=0 is impossible. -/
theorem Q.exclude (h : Q i j k) (hx : Path i x) (hy : Path j y) (hz : Path k z) :
    ¬ ZeroSum x y z := by
  induction hx generalizing j k y z with
  | free => exact ((Q.closed h).1 rfl).elim
  | stop i =>
    intro e
    have hl := Each.lengths (R := sum0) e
    rw [hy.one (Q.closed h).2.1 hl.1.symm, hz.one (Q.closed h).2.2.1 (hl.1.trans hl.2).symm] at e
    exact (show ¬ sum0 1 1 1 by unfold sum0; decide) e.1
  | @step i a u ha hu ih =>
    intro e
    have hl := Each.lengths (R := sum0) e
    have len : 1 < (a.a :: dil a.c u).length := by
      rw [List.length_cons, dil_size]
      exact Nat.succ_lt_succ hu.pos
    obtain ⟨b, hb, v, hv, rfl⟩ := hy.split (hl.1 ▸ len)
    obtain ⟨c, hc, w, hw, rfl⟩ := hz.split ((hl.1.trans hl.2) ▸ len)
    obtain ⟨hp, e1, e2, hs⟩ := (Q.closed h).2.2.2 a ha b hb c hc e.1
    have tail := (zero_cons.mp e).2
    rw [← e1, ← e2] at tail
    exact ih hs hv hw (Signed.pull hp tail)

end Shannon.Seven
