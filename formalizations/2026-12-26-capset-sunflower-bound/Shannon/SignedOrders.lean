module

public import Shannon.SignedArms

@[expose] public section

/-!
# Combining orders on subsets

An entry holds four prices on the same subset of the low positions.
To extend an ordinary arm we give a previous entry, a new position,
and a supporting line. The two arms can pick different predecessors.
A marked arm can start on this subset or extend an earlier marked arm.

Entries are stored newest first, with the empty subset as default.
The subset mask is computed from the predecessors. Before combining
prices we check freshness and agreement of the resulting masks. A
failed check falls back to a valid entry.
-/

namespace Shannon.Axial.Chains
open Tensor Target Tangent Schedule

structure State where
  mask : ℕ
  arms : Arms

structure Pick where
  back : ℕ
  bit : ℕ
  line : ℕ

/-- One ordinary choice uses 8 bits for the line, 4 for the new position
and 8 for the offset. The correctness argument works for any choices. -/
def pick (n : ℕ) : Pick := ⟨n/4096%256,n/256%16,n%256⟩

def mask (s : State) (c : Pick) := s.mask ||| 2^c.bit

def Fits (n m : ℕ) (s : State) (c : Pick) : Prop :=
  c.bit < n ∧ s.mask.testBit c.bit = false ∧ mask s c = m

instance (n m s c) : Decidable (Fits n m s c) := by unfold Fits; infer_instance

def lowSet (n m : ℕ) :=
  ((Finset.range n).filter (fun j => m.testBit j = true)).image (fun j => j+2)

lemma fresh {i : ℕ} (hi : i < 2) (n m : ℕ) : i ∉ lowSet n m := by
  simp only [lowSet,Finset.mem_image]
  rintro ⟨j,_,rfl⟩
  omega

lemma empty (n : ℕ) : lowSet n 0 = ∅ := by simp [lowSet]

lemma full (n : ℕ) : lowSet n (2^n-1) = (Finset.range n).image (fun i => i+2) := by
  unfold lowSet
  rw [Finset.filter_true_of_mem]
  intro i hi
  simp [Nat.testBit_two_pow_sub_one,Finset.mem_range.mp hi]

lemma Fits.correct {n m : ℕ} {s : State} {c : Pick} (h : Fits n m s c) :
    c.bit+2 ∉ lowSet n s.mask ∧ lowSet n m = insert (c.bit+2) (lowSet n s.mask) := by
  obtain ⟨hn,ht,rfl⟩ := h
  constructor
  · simp [lowSet,ht]
  · have e : (Finset.range n).filter (fun j => (mask s c).testBit j = true) =
        insert c.bit ((Finset.range n).filter (fun j => s.mask.testBit j = true)) := by
      ext i
      by_cases hi : c.bit = i
      · subst i
        simp [mask,Nat.testBit_two_pow,hn]
      · simp [mask,Nat.testBit_two_pow,hi,Ne.symm hi]
    rw [lowSet,lowSet,e,Finset.image_insert]

variable (b : Book) (f : Job)

def initial : State := ⟨0,f.origin⟩

def read (w : List State) (c : Pick) := w[c.back]?.getD (initial f)

def assigned (a : Arms) (k : ℕ) := if k = 0 then a.r else a.t

/-- A single byte starts a mark on the current subset. Otherwise the
low byte is the inner line and the higher bytes give one plus a pick. -/
def marked (w : List State) (m : ℕ) (g h : Price) (k code : ℕ) :=
  let x := f.factor k
  let c := pick (code/256-1)
  let s := read f w c
  if 256 ≤ code ∧ Fits f.size m s c then
    let v := f.factor (c.bit+2)
    Grid.support f.grid b c.line (v * Grid.support f.grid b (code%256) (x*s.arms.g) s.arms.h)
      (assigned s.arms k + v * f.center)
  else Grid.support f.grid b (code%256) (x*h) g

def entry (w : List State) (i j : Pick) (r t : ℕ) : State :=
  let a := read f w i
  let c := read f w j
  let m := mask a i
  if Fits f.size m a i ∧ Fits f.size m c j then
    let v := f.factor (i.bit+2)
    let g := if a.mask = 0 then f.single (i.bit+2) i.line else
      Grid.support f.grid b i.line (v*a.arms.h) (a.arms.g + v*f.center)
    let h := Grid.support f.grid b j.line (f.factor (j.bit+2)*c.arms.g) c.arms.h
    ⟨m,g,h,marked b f w m g h 0 r,marked b f w m g h 1 t⟩
  else initial f

/-- From the low bits upwards, two 20-bit ordinary picks (g then h)
followed by two 28-bit marked instructions (r then t). -/
def step (w : List State) (code : ℕ) :=
  entry b f w (pick code) (pick (code >>> 20)) ((code >>> 40) % 2^28) (code >>> 68) :: w

def run (program : List ℕ) := (program.foldl (step b f) []).headD (initial f)

noncomputable section
namespace Input

variable {α : Type} {T : Graph} {b : Book} {f : Job} {M : Panel T f.grid} {D : Input α b f M}

def Correct (D : Input α b f M) (s : State) := D.Good (lowSet f.size s.mask) s.arms

namespace Starts
variable (hD : D.Starts)
include hD

lemma first_ok : D.Correct (initial f) := by
  simp only [Correct,initial,Chains.empty]
  exact hD.empty

variable {w : List State}

lemma read_ok (H : ∀ s ∈ w, D.Correct s) (c : Pick) : D.Correct (read f w c) := by
  unfold read
  cases e : w[c.back]? with
  | none => exact hD.first_ok
  | some s => exact H s (List.mem_of_getElem? e)

lemma marked_ok (H : ∀ s ∈ w, D.Correct s) {m : ℕ} {g h : Price}
    (hg : D.Earn (lowSet f.size m) none 1 g)
    (hh : D.Earn (lowSet f.size m) none 2 h)
    (k : ℕ) (hk : k < 2) (code : ℕ) :
    D.Earn (insert k (lowSet f.size m)) (some k) 1 (marked b f w m g h k code) := by
  unfold marked
  dsimp only
  split
  next he =>
    let c := pick (code/256-1)
    let s := read f w c
    have hs : D.Good (lowSet f.size s.mask) s.arms := hD.read_ok H c
    have hr : D.Earn (insert k (lowSet f.size s.mask)) (some k) 1 (assigned s.arms k) := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
      · exact hs.r
      · exact hs.t
    obtain ⟨hn,eq⟩ := he.2.correct
    rw [eq]
    exact next_mark hs.g hs.h hr (fresh hk _ _) hn (by omega) _ _
  next =>
    have h₀ := fresh hk f.size m
    exact hh.append (by decide) (hg.marked h₀) h₀ _

lemma entry_ok (H : ∀ s ∈ w, D.Correct s) (i j : Pick) (r t : ℕ) :
    D.Correct (entry b f w i j r t) := by
  unfold entry
  dsimp only
  split
  next he =>
    have a := hD.read_ok H i
    have c := hD.read_ok H j
    unfold Correct at a c
    obtain ⟨hi,ei⟩ := he.1.correct
    obtain ⟨hj,ej⟩ := he.2.correct
    have g : D.Earn (lowSet f.size (mask (read f w i) i)) none 1
        (if (read f w i).mask = 0 then f.single (i.bit+2) i.line else
          Grid.support f.grid b i.line (f.factor (i.bit+2)*(read f w i).arms.h)
            ((read f w i).arms.g + f.factor (i.bit+2)*f.center)) := by
      rw [ei]
      split
      next e => rw [e,Chains.empty]; exact hD.single _ _
      next => exact a.h.sum (by decide) a.g hi rfl i.line
    have h := c.g.append (by decide) c.h hj j.line
    rw [← ej] at h
    exact ⟨g,h,hD.marked_ok H g h 0 (by decide) r,hD.marked_ok H g h 1 (by decide) t⟩
  next => exact hD.first_ok

theorem program_ok (program : List ℕ) : D.Correct (run b f program) := by
  have go (w : List State) (H : ∀ s ∈ w, D.Correct s) :
      D.Correct ((program.foldl (step b f) w).headD (initial f)) := by
    induction program generalizing w with
    | nil =>
      cases w with
      | nil => exact hD.first_ok
      | cons a w => exact H _ (by simp : a ∈ a::w)
    | cons i l ih =>
      apply ih
      intro s hs
      rcases List.mem_cons.mp hs with rfl|h
      · exact hD.entry_ok H _ _ _ _
      · exact H s h
  exact go [] (by simp)

end Starts
end Input
end
end Shannon.Axial.Chains
