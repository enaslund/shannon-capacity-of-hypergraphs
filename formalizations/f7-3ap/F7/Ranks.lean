module

public import F7.Lanes
public import F7.Auxiliary

/-!
# Ranks for a fixed triple of labels

Each entry in a row of the inverse order is a 20-bit number. The low
12 bits give the rank, starting at one. The next eight bits indicate
the exceptional midpoint patterns allowed at this rank. Zero denotes
a missing entry. A returned column may put one rank in several rows.
-/

@[expose] public section
namespace Shannon.Seven

def bits (f : Three Bool) := f.1.toNat + 2 * f.2.1.toNat + 4 * f.2.2.toNat

/-- Flag patterns are indexed by three bits. The masks 0xaa, 0xcc
and 0xf0 single out the patterns hitting each position. Remove those
forbidden by the protection rule, obtaining all eight answers at once. -/
def Plan.mask (p : Plan) (s : Layout) :=
  let a := if s.1.high p.labels.1 then 0xaa else 0
  let b := if s.2.1.high p.labels.2.1 then 0xcc else 0
  let c := if s.2.2.high p.labels.2.2 then 0xf0 else 0
  let u := if p.selected.1 then (if p.share then a &&& (b ||| c) else 0) else a
  let v := if p.selected.2.1 then (if p.selected.2.2 then b &&& c else 0) else b
  255 - (u ||| v ||| (if p.selected.2.2 then 0 else c))

lemma Plan.cover (p : Plan) (s : Layout) (f : Three Bool) :
    p.permits s f → (p.mask s >>> bits f) % 2 = 1 := by
  unfold permits mask
  generalize s.1.high p.labels.1 = a
  generalize s.2.1.high p.labels.2.1 = b
  generalize s.2.2.high p.labels.2.2 = c
  generalize p.selected.1 = x
  generalize p.selected.2.1 = y
  generalize p.selected.2.2 = z
  generalize p.share = u
  rcases f with ⟨i,j,k⟩
  revert a b c x y z u i j k
  decide +kernel

structure Ranks where
  data : ℕ
  deriving Inhabited

namespace Ranks

def atId (r : Ranks) (j : ℕ) := (r.data >>> (20 * j)) % 4096
def flagsAt (r : Ranks) (j : ℕ) := (r.data >>> (20 * j + 12)) % 256
def admits (r : Ranks) (f : Three Bool) (j : ℕ) := (r.flagsAt j >>> bits f) % 2 == 1

/-- The lanes are indexed by triples of auxiliary labels
(midpoint, first endpoint, second endpoint). -/
def project (l : List Key) (m : ℕ) (p : Key → ℕ) : Ranks → ℕ
  | ⟨w⟩ => Lanes.scatter l p m (atId ⟨w⟩)

def allowed (l : List Key) (m : ℕ) (a b c : Bool) : Ranks → ℕ
  | ⟨w⟩ => Lanes.scatter l Prod.fst m (fun j => if admits ⟨w⟩ (a,b,c) j then 4096 else 0)

/-- Specialize the masks on the eight possible patterns, so entries
can be shared across all comparisons in the same order. -/
def mask (l : List Key) (m : ℕ) (r : Ranks) (f : Three Bool) : ℕ :=
  if f.1 then
    if f.2.1 then
      if f.2.2 then allowed l m true true true r else allowed l m true true false r
    else
      if f.2.2 then allowed l m true false true r else allowed l m true false false r
  else
    if f.2.1 then
      if f.2.2 then allowed l m false true true r else allowed l m false true false r
    else
      if f.2.2 then allowed l m false false true r else allowed l m false false false r

def test (l : List Key) (m : ℕ) (x y z : Ranks) (f : Three Bool) : Bool :=
  Lanes.check (Lanes.pack l (fun _ => 1))
    (project l m (fun t => t.2.1) x)
    (project l m Prod.fst y)
    (project l m (fun t => t.2.2) z)
    (mask l m y f)

variable {x y z : Ranks} {i j k m : ℕ} {f : Three Bool} {l : List Key}

private lemma proj (r : Ranks) (p : Key → ℕ) :
    project l m p r = Lanes.pack l (fun t => if p t < m then r.atId (p t) else 0) :=
  Lanes.scatter_eq l p m _

private lemma mask_eq (r : Ranks) (u : Three Bool) :
    mask l m r u =
      Lanes.pack l (fun t => if decide (t.1 < m) && r.admits u t.1 then 4096 else 0) := by
  have h : mask l m r u = allowed l m u.1 u.2.1 u.2.2 r := by
    rcases u with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl
  rw [h, allowed, Lanes.scatter_eq]
  congr 1
  funext t
  by_cases ht : t.1 < m <;> simp [ht]

theorem sound (ok : test l m x y z f) (h : (j,i,k) ∈ l)
    (hi : i < m) (hj : j < m) (hk : k < m)
    (hp : y.admits f j) (h₁ : y.atId j ≤ x.atId i) (h₂ : y.atId j ≤ z.atId k) :
    x.atId i = y.atId j ∧ y.atId j = z.atId k := by
  rw [test, proj, proj, proj, mask_eq] at ok
  have bound (r : Ranks) (p : Key → ℕ) (t : Key) :
      (if p t < m then r.atId (p t) else 0) < 4096 := by
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  simpa [hi, hj, hk] using Lanes.sound h _ _ _ _
    (bound _ _) (bound _ _) (bound _ _) ok
    (by simp [hj, hp]) (by simpa [hi, hj]) (by simpa [hj, hk])

end Ranks

namespace Table

def items (a : Bool) :=
  (List.range 16).flatMap fun i => (points a i).map fun p => (i,p)

def coord (p : ℕ × ℕ) : F × F := (↑p.1, ↑p.2)
def address (p : F × F) := 5 * (7 * p.1.val + p.2.val)

/-- Reverse index of a table, with five bits per point. Zero denotes
a missing point. A nonzero entry records the block number plus one. -/
def index (b : Bool) :=
  (items b).foldr (fun t v => ((t.1+1) <<< address (coord t.2)) + v) 0

def owner (b : Bool) (p : F × F) : Option ℕ :=
  let d := (index b >>> address p) % 32
  if d = 0 then none else some (d-1)

/-- Determine the last point by the first two. -/
def triples (a b c : Bool) : List Key :=
  (items a).flatMap fun x => (items b).filterMap fun y =>
    (owner c (coord y.2 + coord y.2 - coord x.2)).map fun k => (y.1,x.1,k)

private lemma item {a : Bool} {i : ℕ} {p : ℕ × ℕ} (hi : i < 16) (hp : p ∈ points a i) :
    (i,p) ∈ items a :=
  List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hi, List.mem_map.mpr ⟨_, hp, rfl⟩⟩

private lemma lookup {c : Bool} {k : ℕ} {r : ℕ × ℕ} (he : (k,r) ∈ items c) :
    owner c (coord r) = some k := by
  have ok : ∀ b, (items b).all (fun t => decide (owner b (coord t.2) = some t.1)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp (ok c) (k,r) he
  exact of_decide_eq_true h

lemma hit {a b c : Bool} {i j k : ℕ} {x y z : Word} (hi : i < 16) (hj : j < 16) (hk : k < 16)
    (hx : x ∈ cell a i) (hy : y ∈ cell b j) (hz : z ∈ cell c k) (h : ap x y z) :
    (j,i,k) ∈ triples a b c := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨r, hr, rfl⟩ := hz
  have e : coord q + coord q - coord p = coord r := by
    rw [sub_eq_iff_eq_add, add_comm (coord r)]
    exact (Prod.ext h.1 h.2.1 : coord p + coord r = coord q + coord q).symm
  refine List.mem_flatMap.mpr ⟨_, item hi hp,
    List.mem_filterMap.mpr ⟨_, item hj hq, ?_⟩⟩
  simp only [e, lookup (item hk hr), Option.map_some]

end Table

def tailTriples : List Key :=
  tailIds.flatMap fun j => (tailPairs[j]?.getD []).map fun t => (j,t)

theorem tail_hit {i j k : ℕ} {x y z : Word} (hi : i ∈ tailIds) (hj : j ∈ tailIds)
    (hk : k ∈ tailIds) (hx : x ∈ band (tailAtoms i)) (hy : y ∈ band (tailAtoms j))
    (hz : z ∈ band (tailAtoms k)) (h : ap x y z) : (j,i,k) ∈ tailTriples :=
  List.mem_flatMap.mpr ⟨_, hj, List.mem_map.mpr
    ⟨_, List.contains_iff_mem.mp (tail_obstruction hi hj hk hx hy hz h), rfl⟩⟩

end Shannon.Seven
