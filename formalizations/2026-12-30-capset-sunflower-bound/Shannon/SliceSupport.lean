module

public import Shannon.AxialIteration
public import Shannon.SliceWords
public import Shannon.RegionNode

@[expose] public section

/-!
# The two projected arms

Both translation parameters act on the first trit. One translation
suffices for a large arm. A small arm avoids both translations.
The same support calculation will apply before and after projection.
-/

noncomputable section
namespace Shannon.Axial.Slice
open Tensor Target Ternary

abbrev Site := ℕ × Word
abbrev Letter := Fin 2 × Fin 2 × (Fin 6 → Trit)

def weak (x y z : Letter) : Prop :=
  S2 x.1 y.1 z.1 ∧ S2 x.2.1 y.2.1 z.2.1 ∧ ∀ j, C3 (x.2.2 j) (y.2.2 j) (z.2.2 j)

def letter (s : Site) : Letter := (bit s.1,bit (s.1/2),Base.point s.2)

def sites (l : List ℕ) : List Site :=
  rows.flatMap fun r => if r.1/4 ∈ l then r.2.map (Prod.mk r.1) else []

def Listed (x : Site) := ∃ l, (x.1,l) ∈ rows ∧ x.2 ∈ l

theorem mem {x : Site} {l : List ℕ} : x ∈ sites l ↔ x.1/4 ∈ l ∧ Listed x := by
  simp only [sites,List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,w⟩,hi,h⟩
    split at h
    next u =>
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact ⟨u,w,hi,ha⟩
    · simp at h
  · rintro ⟨hi,w,hw,hx⟩
    exact ⟨(x.1,w),hw,by rw [ite_eq_left hi]; exact List.mem_map.mpr ⟨x.2,hx,rfl⟩⟩

def possible (i j k : ℕ) : Bool := crosses i j k || crosses j i k

theorem read {x y z : Site} (hx : Listed x) (hy : Listed y) (hz : Listed z)
    (h : weak (letter x) (letter y) (letter z)) :
    possible (x.1/4) (y.1/4) (z.1/4) = true ∨ (x=y ∧ y=z) := by
  obtain ⟨a,ha,xa⟩ := hx
  obtain ⟨b,hb,yb⟩ := hy
  obtain ⟨c,hc,zc⟩ := hz
  have e := WordCheck.check form pairs _ _ _ _ _ _ ha hb hc _ _ _ xa yb zc (by
    intro i
    refine Fin.lastCases ?_ h.2.2 i
    rw [show Fin.last 6 = 6 from rfl,pad _ ha _ xa,pad _ hb _ yb,pad _ hc _ zc]
    exact C3_diag _)
  exact e.imp (table h.1 h.2.1) fun ⟨u,v,r,s⟩ => ⟨Prod.ext u r,Prod.ext v s⟩

def ordinary (i : Role) := [if left i then 3 else 4,5] ++
  if i=2 ∨ i=5 then [6] else if i=3 ∨ i=6 then [7] else []

def marks (i : Role) : List ℕ := [if left i then 8 else 9]

def labels (i : Role) (a : Trit) : List ℕ :=
  if i = 0 then [a.val] else ordinary i ++ marks i ++ [10]

def move (a : Trit) (x : Letter) : Letter :=
  (x.1,x.2.1,fun j => if j=0 then x.2.2 j + a else x.2.2 j)

def total (d : Shift) := d.1 + d.2

def present (l : List ℕ) (x : Letter) := ∃ s ∈ sites l, letter s = x

def arm (i : Role) (d : Shift) (x : Letter) :=
  ∃ s ∈ sites (labels i 0), move (total d) (letter s) = x

private lemma relocate {x y z : Letter} {a b c d e f : Trit} (eq : a+b+c = d+e+f)
    (h : weak (move d x) (move e y) (move f z)) :
    weak (move a x) (move b y) (move c z) := by
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  have k := h.2.2 i
  simp only [move,C3] at k ⊢
  split_ifs at k ⊢
  · convert k using 1
    calc
      _ = x.2.2 i + y.2.2 i + z.2.2 i + (a+b+c) := by abel
      _ = _ := by rw [eq]; abel
  · exact k

private theorem centers : ∀ a : Trit, ∀ x ∈ sites [0], ∃ y ∈ sites [a.val],
    (letter y).1 = (letter x).1 ∧ (letter y).2.1 = (letter x).2.1 ∧
    ∀ j, (letter y).2.2 j = (move a (letter x)).2.2 j := by decide +kernel

private lemma locate {x : Site} {i : Role} {a : Trit} (hx : x ∈ sites (labels i 0))
    (hi : i=0 ∨ a=0) : present (labels i a) (move a (letter x)) := by
  rcases hi with rfl|rfl
  · obtain ⟨y,hy,e,f,g⟩ := centers a x hx
    exact ⟨y,hy,Prod.ext e (Prod.ext f (funext g))⟩
  exact ⟨x,hx,Prod.ext rfl (Prod.ext rfl (by funext j; simp [move]))⟩

set_option maxHeartbeats 2000000 in
private theorem exclusions : ∀ i j k d, allow i j k d = false →
    ∃ a b c : Trit, (i=0 ∨ a=0) ∧ (j=0 ∨ b=0) ∧ (k=0 ∨ c=0) ∧
      a+b+c = total d ∧ ∀ u ∈ labels i a, ∀ v ∈ labels j b, ∀ w ∈ labels k c,
        possible u v w = false ∧ ¬(u=v ∧ v=w) := by
  simp only [Prod.forall]
  decide +kernel

theorem exclude {i j k : Role} {a b c : Shift} {x y z : Letter}
    (hx : arm i a x) (hy : arm j b y) (hz : arm k c z) (h : weak x y z) :
    allow i j k (a+b+c) = true := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  obtain ⟨z,hz,rfl⟩ := hz
  by_contra! bad
  obtain ⟨d,e,f,hx',hy',hz',he,ban⟩ := exclusions _ _ _ _ (by simpa using bad)
  obtain ⟨r,hr,er⟩ := locate hx hx'
  obtain ⟨s,hs,es⟩ := locate hy hy'
  obtain ⟨t,ht,et⟩ := locate hz hz'
  obtain ⟨ar,br⟩ := mem.mp hr
  obtain ⟨as',bs⟩ := mem.mp hs
  obtain ⟨at',bt⟩ := mem.mp ht
  have q := read br bs bt (by
    rw [er,es,et]
    exact relocate (he.trans (by simp [total]; abel)) h)
  obtain ⟨no,ne⟩ := ban _ ar _ as' _ at'
  exact ne (by
    rcases q with p|⟨rfl,rfl⟩
    · simp [no] at p
    exact ⟨rfl,rfl⟩)

end Shannon.Axial.Slice
