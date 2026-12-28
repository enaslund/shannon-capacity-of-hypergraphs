module

public import Shannon.AdmRegister

@[expose] public section

/-!
# Joining class estimates

The arithmetic can reuse two estimates from different orderings only
after matching their sets of positions. A split entry supplies both
pieces of its even class together.
-/
namespace Shannon.Adm.Partition
open Tensor

structure MergeRule where
  index : ℕ
  tree : Tree
  correct : classCheck index tree = true

def baseRule : MergeRule := ⟨0,.leaf 0,by decide +kernel⟩

namespace Table

variable (t : Table) (r : ℕ → ℕ)

def mask (j : ℕ) := (t.get (r j)).mask
def group (j : ℕ) (k : ℕ) := (t.get (r (j+k))).read (t.mask r j) k

def join (u : MergeRule) :=
  let s := t.mask r 0
  let p := t.mask r 5
  if s.Separate p then
    Entry.part (s.combine p) u.index (rectangleSum s (t.bank fun j => r (10+j)) (t.group r 0) (t.group r 5) u.tree)
  else empty

def close : Entry :=
  let s := t.mask r 0
  if uniqueFree s (r 3) then
    .form (mainForm (t.sign (r 4)) (t.group r 0 0) (t.group r 0 1) (t.group r 0 2))
  else empty

def pieces (s : Layout) :=
  let p := (t.get (r 5)).pair s
  if r 6 = 0 then p else p.swap

def cutData : CutData Linear :=
  let s := t.mask r 3
  let p := t.pieces r s
  ⟨⟨t.group r 0 0,t.group r 0 1,t.group r 0 2⟩,
   ⟨t.group r 3 0,p.1,(t.get (r 4)).read s 2,p.2⟩⟩

def cut (extra : Bool) : Entry :=
  let s := t.mask r 0
  let p := t.mask r 3
  if s.Separate p then
    let eval := (t.cutData r).run s (t.bank fun i => r (7+i))
    if extra then .part (s.combine p) 3 (eval (cutR 0 1))
    else .split (s.combine p) (eval (cutU 0)) (eval (cutW 1))
  else empty

variable {t} {V : Global adm} {y : ℕ → ℝ} {w : World} {b : Book}

lemma Safe.group (h : Safe V y w t) (j i) :
    Paid V y w (t.mask r j) i (t.group r j i) := (h.get _).read _ _

lemma Safe.join (hy : Box y) (h : Safe V y w t) (u) :
    Right V y w (t.join r u) := by
  simp only [Table.join]
  split
  next e => exact merge_ok hy (h.bank _) (h.group r 0) (h.group r 5) e u.correct
  · exact empty_ok

lemma Safe.close (hy : Box y) (h : Safe V y w t) (hw : MatchWorld V b y w) :
    Right V y w (t.close r) := by
  simp only [Table.close]
  split
  next e => exact finish_ok hy hw (h.sign _) e (h.group r 0 0) (h.group r 0 1) (h.group r 0 2)
  · exact empty_ok

lemma Safe.prepared (h : Safe V y w t) :
    PreparedCut V y w (t.mask r 0) (t.mask r 3) (t.cutData r) := by
  refine ⟨h.group r 0 0,h.group r 0 1,h.group r 0 2,h.group r 3 0,(h.get _).read _ _,?_⟩
  have e := (h.get (r 5)).pair (t.mask r 3)
  simp only [cutData,pieces]
  split
  · exact e
  · exact e.swap

lemma Safe.cut (hy : Box y) (h : Safe V y w t) (extra : Bool) :
    Right V y w (t.cut r extra) := by
  simp only [Table.cut]
  split
  next d =>
    split
    · exact (h.prepared r).plus hy (h.bank _) d (by decide +kernel)
    · exact (h.prepared r).pair hy (h.bank _) d (by decide +kernel) (by decide +kernel)
  · exact empty_ok

end Table

def start (b : Book) (i j : ℕ) : Entry :=
  let a := Fin.ofNat 3 j
  .part (Layout.slot i) a.val (vec (stencil b i) a)

def startPair (b : Book) (z : Tr Term) (i : ℕ) : Entry :=
  .part (Layout.slot i) 3 (paired z (stencil b i) 1)

variable {V : Global adm} {y : ℕ → ℝ} {w : World} {s : Book}

lemma MatchWorld.start (h : MatchWorld V s y w) (i j) :
    Right V y w (start s i j) := h.point i (Fin.ofNat 3 j)

lemma MatchWorld.startPair (hy : Box y) (h : MatchWorld V s y w) {z}
    (hz : Supports V y z) (i) : Right V y w (startPair s z i) :=
  h.pair hy hz i 1 (by decide)

end Shannon.Adm.Partition
