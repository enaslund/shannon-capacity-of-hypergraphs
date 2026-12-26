module

public import Shannon.Products
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Marked positions and paired final positions

A binary word is represented by its finite set of zero positions. There
is no bound on the size of this set in either projection theorem. The
finite checks are carried out by the kernel on a compressed alphabet.
-/

namespace Shannon.Orders

/-- An actual cell has an initial A₂ role and a set of zero positions. -/
abbrev Cell (ι : Type) := Fin 3 × Finset ι

variable {ι : Type} [DecidableEq ι]

def digit (j : ι) (x : Cell ι) : Fin 2 := if j ∈ x.2 then 0 else 1

/-- The weak relation in the physical product, with all-one padding. -/
def physical : Weak (Cell ι) := fun x y z ↦
  Ak 2 x.1 y.1 z.1 ∧ ∀ j, S2 (digit j x) (digit j y) (digit j z)

def centre : Cell ι := (0, ∅)

def advance (r : Fin 3) : Fin 3 := if r = 1 then 2 else 1

def ordinary (x : Cell ι) : Fin 3 := (advance^[x.2.card]) x.1

def moved (e : Option ι) (x : Cell ι) : Bool :=
  match e with
  | none => false
  | some j => decide (x = (0, {j}))

def label (e : Option ι) (x : Cell ι) : Fin 3 :=
  if moved e x then 2 else ordinary x

@[simp] lemma label_none (x : Cell ι) : label none x = ordinary x := rfl

private lemma advance_ne_zero (r : Fin 3) : advance r ≠ 0 := by
  unfold advance
  split <;> decide

lemma ordinary_zero (x : Cell ι) : ordinary x = 0 ↔ x = centre := by
  rcases x with ⟨q,Z⟩
  by_cases h : Z = ∅
  · subst Z
    simp [ordinary, centre]
  · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    simp only [ordinary, centre, Prod.mk.injEq, h, and_false, iff_false]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hn, Function.iterate_succ_apply']
    exact advance_ne_zero _

lemma label_zero (e : Option ι) (x : Cell ι) : label e x = 0 ↔ x = centre := by
  unfold label
  split
  next h =>
    cases e with
    | none => simp [moved] at h
    | some j =>
      simp only [moved, decide_eq_true_eq] at h
      subst x
      simp [centre]
  next => exact ordinary_zero x

lemma centred (x y z : Cell ι) (hx : x = centre) (h : physical x y z) :
    y = z := by
  subst x
  have ha : ∀ b c : Fin 3, Ak 2 0 b c → b = c := by unfold Ak; decide
  have hs : ∀ b c : Fin 2, S2 1 b c → b = c := by unfold S2; decide
  apply Prod.ext (ha _ _ h.1)
  ext j
  have hj := hs (digit j y) (digit j z) (by simpa [digit, centre] using h.2 j)
  simpa [digit] using congrArg (fun d : Fin 2 ↦ d = 0) hj

lemma rotate {x y z : Cell ι} (h : physical x y z) : physical y z x := by
  have ha : ∀ a b c : Fin 3, Ak 2 a b c → Ak 2 b c a := by unfold Ak; decide
  have hs : ∀ a b c : Fin 2, S2 a b c → S2 b c a := by unfold S2; decide
  exact ⟨ha _ _ _ h.1, fun j ↦ hs _ _ _ (h.2 j)⟩

/-- Marked and unmarked labels both give A₂ quotients. -/
theorem signed_projection (e : Option ι) {x y z : Cell ι} (h : physical x y z) :
    Ak 2 (label e x) (label e y) (label e z) := by
  by_cases hx : label e x = 0
  · exact .inr (.inr (.inl ⟨hx, congrArg _ (centred x y z ((label_zero e x).mp hx) h)⟩))
  by_cases hy : label e y = 0
  · have eq := centred y z x ((label_zero e y).mp hy) (rotate h)
    exact .inr (.inr (.inr (.inl ⟨hy, congrArg _ eq.symm⟩)))
  by_cases hz : label e z = 0
  · have eq := centred z x y ((label_zero e z).mp hz) (rotate (rotate h))
    exact .inr (.inr (.inr (.inr ⟨hz, congrArg _ eq⟩)))
  exact .inr (.inl ⟨hx,hy,hz⟩)

/-- Finite states 0,1,2 are unchanged roles. State 3 means (1,2). -/
def state (e : Option ι) (x : Cell ι) : Fin 4 :=
  if moved e x then 3 else (ordinary x).castSucc

def initial (s : Fin 4) : Fin 3 :=
  if s = 0 then 0 else if s = 2 then 2 else 1

def changed (s : Fin 4) : Fin 3 :=
  if s = 0 then 0 else if s = 1 then 1 else 2

lemma initial_state (e : Option ι) (x : Cell ι) : initial (state e x) = ordinary x := by
  unfold state
  split
  next h =>
    cases e with
    | none => simp [moved] at h
    | some j =>
      simp only [moved, decide_eq_true_eq] at h
      subst x
      simp [ordinary, advance, initial]
  next =>
    have h : ∀ i : Fin 3, initial i.castSucc = i := by decide
    exact h _

lemma changed_state (e : Option ι) (x : Cell ι) : changed (state e x) = label e x := by
  have h : ∀ i : Fin 3, changed i.castSucc = i := by decide
  unfold state label
  split <;> simp [h, show changed 3 = 2 by rfl]

private lemma state_zero {e : Option ι} {x : Cell ι} (h : state e x = 0) :
    x = centre := by
  apply (ordinary_zero _).mp
  rw [← initial_state e x, h]
  rfl

/-- A triple through state zero has *equal pairs* of other labels. -/
def rigid : Weak (Fin 4) := fun a b c ↦
  (a = 0 → b = c) ∧ (b = 0 → c = a) ∧ (c = 0 → a = b)

theorem compressed (e : Option ι) {x y z : Cell ι} (h : physical x y z) :
    rigid (state e x) (state e y) (state e z) :=
  ⟨fun hx ↦ congrArg _ (centred x y z (state_zero hx) h),
    fun hy ↦ congrArg _ (centred y z x (state_zero hy) (rotate h)),
    fun hz ↦ congrArg _ (centred z x y (state_zero hz) (rotate (rotate h)))⟩

def drop (j : ι) (x : Cell ι) : Cell ι := (x.1, x.2.erase j)

lemma physical_drop (j : ι) {x y z : Cell ι} (h : physical x y z) :
    physical (drop j x) (drop j y) (drop j z) := by
  refine ⟨h.1, ?_⟩
  intro k
  by_cases hk : k = j
  · subst k
    simp [drop, digit, S2]
  · simpa [digit, drop, hk] using h.2 k

/-- A path stores the signed label and the next leaf. Leaf zero is the
doubled block. Leaves one and two are the independent components of the
other binary block. The centre has only one leaf. -/
abbrev Path := Fin 3 × Fin 3

def side (t : Fin 3) : Fin 2 := if t = 0 then 0 else 1

def projects : Weak Path := fun x y z ↦
  Ak 2 x.1 y.1 z.1 ∧
  (x.1 = y.1 → y.1 = z.1 →
    S2 (side x.2) (side y.2) (side z.2) ∧
    (side x.2 = 1 → side y.2 = 1 → side z.2 = 1 → x.2 = y.2 ∧ y.2 = z.2))

/-- Appending the last digit to a compressed residual cell. -/
def step (last : Bool) (u : Fin 4 × Fin 2) : Path :=
  if u.2 = 1 then (changed u.1, 2)
  else if u.1 = 0 then (if last then 2 else 1, 1)
  else (advance (initial u.1), 0)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
theorem step_check :
    ∀ (last : Bool) (x y z : Fin 4 × Fin 2),
      (last = true → x.1 ≠ 3 ∧ y.1 ≠ 3 ∧ z.1 ≠ 3) →
      rigid x.1 y.1 z.1 → S2 x.2 y.2 z.2 →
      projects (step last x) (step last y) (step last z) := by
  unfold projects Ak rigid S2
  simp only [Prod.forall]
  intro last
  cases last <;> decide +kernel

def path (e : Option ι) (j : ι) (x : Cell ι) : Path :=
  step (decide (e = some j)) (state e (drop j x), digit j x)

private lemma cannot_move (j : ι) (x : Cell ι) : state (some j) (drop j x) ≠ 3 := by
  have h : drop j x ≠ (0, {j}) := by
    intro he
    have hm : j ∈ (drop j x).2 := he.symm ▸ Finset.mem_singleton_self j
    simp [drop] at hm
  have h₁ : ∀ q : Fin 3, q.castSucc ≠ 3 := by decide
  simp [state,moved,h,h₁]

theorem last_projection (e : Option ι) (j : ι) {x y z : Cell ι} (h : physical x y z) :
    projects (path e j x) (path e j y) (path e j z) := by
  apply step_check
  · intro he
    rw [decide_eq_true_eq] at he
    subst e
    exact ⟨cannot_move j x, cannot_move j y, cannot_move j z⟩
  · exact compressed e (physical_drop j h)
  · exact h.2 j

private lemma zero_advance {j : ι} {x : Cell ι} (h : j ∈ x.2) :
    ordinary x = advance (ordinary (drop j x)) := by
  have he : x.2.card = (x.2.erase j).card + 1 := (Finset.card_erase_add_one h).symm
  unfold ordinary
  rw [he, Function.iterate_succ_apply']
  rfl

private lemma zero_move (e : Option ι) {j : ι} {x : Cell ι} (h : j ∈ x.2) :
    moved e x = true ↔ e = some j ∧ state e (drop j x) = 0 := by
  cases e with
  | none => simp [moved]
  | some k =>
    constructor
    · intro hm
      simp [moved] at hm
      subst x
      simp at h
      subst k
      simp [state,moved,drop,ordinary]
    · rintro ⟨he,hs⟩
      cases he
      have hc := state_zero hs
      have hx : x = (0, {j}) := by
        refine Prod.ext (show (drop j x).1 = (centre : Cell ι).1 from congrArg Prod.fst hc) ?_
        have h₂ : x.2.erase j = ∅ := congrArg Prod.snd hc
        change x.2 = {j}
        rw [← Finset.insert_erase h, h₂]
        rfl
      simp [moved,hx]

/-- The outer label is independent of which position was chosen last. -/
theorem path_label (e : Option ι) (j : ι) (x : Cell ι) :
    (path e j x).1 = label e x := by
  by_cases h : j ∈ x.2
  · simp only [path,step,digit,h,ite_true,Fin.zero_ne_one,ite_false,label,
      zero_move e h,zero_advance h]
    by_cases hs : state e (drop j x) = 0
    · have ht : ordinary (drop j x) = 0 := (ordinary_zero _).mpr (state_zero hs)
      simp [hs,ht,advance]
    · simp [hs,initial_state]
  · have hx : drop j x = x := by simp [drop,Finset.erase_eq_of_notMem h]
    simp [path, step, digit, h, hx, changed_state]

/-- Choose j for the first positive arm and k for the other. -/
def independent (e : Option ι) (j k : ι) (x : Cell ι) : Path :=
  if label e x = 1 then path e j x else path e k x

lemma independent_label (e : Option ι) (j k : ι) (x : Cell ι) :
    (independent e j k x).1 = label e x := by
  unfold independent
  split <;> exact path_label _ _ _

/-- A single nested quotient, with the last positions chosen independently. -/
theorem independent_projection (e : Option ι) (j k : ι) {x y z : Cell ι}
    (h : physical x y z) :
    projects (independent e j k x) (independent e j k y) (independent e j k z) := by
  unfold projects
  simp only [independent_label]
  refine ⟨signed_projection e h, ?_⟩
  intro h₁ h₂
  have hep (i : ι) := (last_projection e i h).2
    (by simpa only [path_label] using h₁) (by simpa only [path_label] using h₂)
  by_cases hz : label e z = 1
  · simpa only [independent,h₁,h₂,hz,ite_true] using hep j
  · simpa only [independent,h₁,h₂,hz,ite_false] using hep k

/-- A new digit on a common ordinary prefix. A zero at the mark
moves the old centre into the second positive arm. -/
def appendRole (mark : Bool) (q : Fin 3) (d : Fin 2) : Fin 3 :=
  if d = 1 then q else if mark && q == 0 then 2 else advance q

lemma appended (j : ι) (x : Cell ι) (mark : Bool) :
    appendRole mark (ordinary (drop j x)) (digit j x) =
      label (if mark then some j else none) x := by
  have h : ∀ (m : Bool) (s : Fin 4) (d : Fin 2), s ≠ 3 →
      appendRole m (initial s) d = (step m (s,d)).1 := by
    intro m
    cases m <;> decide
  let e := if mark then some j else none
  have hm : decide (e = some j) = mark := by cases mark <;> simp [e]
  have hn : state e (drop j x) ≠ 3 := by
    cases mark
    · have hk : ∀ i : Fin 3, i.castSucc ≠ 3 := by decide
      simp [e, state, moved, hk]
    · exact cannot_move j x
  rw [← path_label e j x, path, hm, ← initial_state e (drop j x)]
  exact h mark _ _ hn

abbrev TwoDigits := Fin 3 × Fin 2 × Fin 2

/-- Cells numbered 4q + 2e + r. The colours are in the order of
the displayed paired inequality, after exchanging the positive outputs. -/
def paired (c : TwoDigits) : Path :=
  let id := 4*c.1.val + 2*c.2.1.val + c.2.2.val
  if id = 3 then (0,2)
  else if id = 5 ∨ id = 8 then (1,0)
  else if id = 1 then (1,1)
  else if id = 6 ∨ id = 11 then (1,2)
  else if id = 0 ∨ id = 4 ∨ id = 10 then (2,0)
  else if id = 2 then (2,1)
  else (2,2)

/-- Every leaf must be exactly the indicated subset of the same
product. The arguments after the digits are the marked and ordinary
roles obtained from the prefix by appending r, and the marked role
obtained by appending e. -/
def supports (p : Path) (q : Fin 3) (e r : Fin 2) (mr ur me : Fin 3) : Prop :=
  (p = (0,2) ↔ q = 0 ∧ e = 1 ∧ r = 1) ∧
  (p = (1,0) ↔ e = 0 ∧ mr = 1) ∧
  (p = (1,1) ↔ e = 0 ∧ mr = 0) ∧
  (p = (1,2) ↔ e = 1 ∧ ur = 2) ∧
  (p = (2,0) ↔ r = 0 ∧ me = 2) ∧
  (p = (2,1) ↔ r = 0 ∧ me = 0) ∧
  (p = (2,2) ↔ r = 1 ∧ me = 1)

set_option synthInstance.maxSize 4096 in
lemma paired_supports :
    ∀ (q : Fin 3) (e r : Fin 2),
      supports (paired (q,e,r)) q e r
        (appendRole true q r) (appendRole false q r) (appendRole true q e) := by
  unfold supports
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma paired_check :
    ∀ (x y z : TwoDigits), Ak 2 x.1 y.1 z.1 →
      S2 x.2.1 y.2.1 z.2.1 → S2 x.2.2 y.2.2 z.2.2 →
      projects (paired x) (paired y) (paired z) := by
  unfold projects Ak S2
  simp only [Prod.forall]
  decide +kernel

def firstRole (e r : ι) (x : Cell ι) : Fin 3 :=
  ordinary (drop r (drop e x))

def pairedPath (e r : ι) (x : Cell ι) : Path :=
  paired (firstRole e r x, digit e x, digit r x)

private lemma digit_drop {e r : ι} (hne : e ≠ r) (x : Cell ι) :
    digit e (drop r x) = digit e x := by simp [digit,drop,hne]

/-- The three estimates from the preceding products refer to precisely the
same sets after restricting the indicated digit. -/
theorem paired_sets {e r : ι} (hne : e ≠ r) (x : Cell ι) :
    supports (pairedPath e r x) (firstRole e r x) (digit e x) (digit r x)
      (label (some r) (drop e x)) (ordinary (drop e x)) (label (some e) (drop r x)) := by
  have same : drop r (drop e x) = drop e (drop r x) := by
    simp only [drop, Finset.erase_right_comm]
  have h₁ := appended r (drop e x) true
  have h₂ := appended r (drop e x) false
  have h₃ := appended e (drop r x) true
  rw [← same, digit_drop hne] at h₃
  rw [digit_drop hne.symm] at h₁ h₂
  have hs := paired_supports (firstRole e r x) (digit e x) (digit r x)
  unfold firstRole at hs
  rw [h₁, h₂, h₃] at hs
  exact hs

/-- The actual physical product projects to the paired signed and ordered
quotients for any prefix length. Each of the two positions occurs once. -/
theorem paired_projection (e r : ι) {x y z : Cell ι} (h : physical x y z) :
    projects (pairedPath e r x) (pairedPath e r y) (pairedPath e r z) :=
  paired_check _ _ _ (signed_projection none (physical_drop r (physical_drop e h)))
    (h.2 e) (h.2 r)

end Shannon.Orders
