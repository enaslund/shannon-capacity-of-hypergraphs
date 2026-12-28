module

public import Mathlib.Data.Nat.BitIndices
public import Shannon.AdmClasses
public import Shannon.Inputs

@[expose] public section

/-!
# Signed products with an optional four-letter factor

A product can carry a single distinguished coordinate, the quotient of
the odd arm of the six-site construction. We form parity classes both
on the full product and after removing its letter of weight one. This
lets a later join insert that letter in a different branch.
-/

namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

/-- A plain product ignores the first component of a word. -/
abbrev Site := Fin 4 × Word

/-- Encode the ordinary positions as a binary mask. -/
structure Area where
  mask : ℕ
  mark : Bool
  deriving DecidableEq, Inhabited

namespace Area

def bits (r : Area) : Mask := r.mask.bitIndices.toFinset
def join (r s : Area) : Area := ⟨r.mask ||| s.mask,r.mark || s.mark⟩
def Separate (r s : Area) := Disjoint r.bits s.bits ∧ (r.mark = false ∨ s.mark = false)

@[simp] lemma bits_empty (m : Bool) : bits ⟨0,m⟩ = ∅ := by simp [bits]
@[simp] lemma bits_one (m : Bool) (j : ℕ) : bits ⟨2^j,m⟩ = {j} := by
  simp [bits]
@[simp] lemma bits_all (m : Bool) (n : ℕ) : bits ⟨2^n-1,m⟩ = Finset.range n := by
  ext; simp [bits,Nat.testBit_two_pow_sub_one]
lemma bits_join (r s : Area) : (r.join s).bits = r.bits ∪ s.bits := by
  ext; simp [bits,join,Nat.testBit_or]

instance (r s : Area) : Decidable (r.Separate s) :=
  decidable_of_iff (r.mask &&& s.mask = 0 ∧ (r.mark = false ∨ s.mark = false)) (by
    simp [Separate,Finset.disjoint_left,bits,Nat.eq_iff_testBit_eq,Nat.testBit_and])

end Area

def stamp : Fin 4 → Sign := ![0,2,2,1]

def name (r : Area) (x : Site) := combine (if r.mark then stamp x.1 else 0, colour r.bits x.2)

def keep (r : Area) (brief : Bool) (x : Site) : Prop :=
  r.mark = true → brief = true → x.1 ≠ 1

noncomputable section

def markSpace (b : Bool) : Host (Fin 4) :=
  if b then ground Schedule.shell ![6,1,10,10] else ⟨fun _ _ _ => True,fun _ => 1⟩

def product (w : Assignment) (r : Area) := cross (markSpace r.mark) (space w r.bits)

variable {Ω : Graph} {V : Global Ω} {w : Assignment} {r s : Area} {e : Bool}
  {a b c : ℝ} {i : ℕ}

def Class (V : Global Ω) (w : Assignment) (r : Area) (brief : Bool) (i : ℕ) (a : ℝ) :=
  Can V (product w r) (fun x => keep r brief x ∧ name r x ∈ part i) a

lemma Class.allow (h : Class V w r true i a) : Class V w r false i a :=
  Can.weaken h (fun _ hx => ⟨by simp [keep],hx.2⟩)

lemma Class.plain (h : Class V w r e i a) (u : r.mark = false) (e' : Bool) :
    Class V w r e' i a :=
  Can.weaken h (fun _ hx => ⟨by simp [keep,u],hx.2⟩)

lemma Class.zero (V : Global Ω) (w : Assignment) (r : Area) (e : Bool) (i : ℕ) :
    Class V w r e i 0 := Can.zero

private lemma mark_project (u : Bool) :
    Projects (markSpace u) (Ak 2) (fun i => if u then stamp i else 0) := by
  cases u
  · exact fun _ _ _ _ => Ak_diag _ _
  · change ∀ i j k : Fin 4, Seeds.H i j k → Ak 2 (stamp i) (stamp j) (stamp k)
    unfold Seeds.H Ak stamp
    decide +kernel

lemma named (w : Assignment) (r : Area) :
    Projects (product w r) (Ak 2) (name r) := by
  have g := (mark_project r.mark).cross (colour_project w r.bits)
  have h : ∀ x y z, column x y z → Ak 2 (combine x) (combine y) (combine z) := by decide +kernel
  exact fun _ _ _ t => h _ _ _ (g _ _ _ t)

def connect (r : Area) (x y : Site) : Site :=
  (if r.mark then x.1 else y.1, sew r.bits x.2 y.2)

lemma name_connect (d : r.Separate s) (x y : Site) :
    name (r.join s) (connect r x y) = combine (name r x,name s y) := by
  simp only [name,Area.bits_join,connect,colour_union d.1,sewn_left (colour_respects _),
    sewn_right (colour_respects _) d.1]
  simp only [Area.join]
  have comm : ∀ a b c, combine (a,combine (b,c)) = combine (combine (a,b),c) ∧
      combine (a,b) = combine (b,a) ∧ combine (0,a) = a := by decide
  have assoc a b c := (comm a b c).1
  have flip a b := (comm a b 0).2.1
  have unit a := (comm a 0 0).2.2
  rcases d.2 with hr|hs
  · simp only [hr,Bool.false_or,Bool.false_eq_true,↓reduceIte,unit]
    rw [assoc,flip _ (colour r.bits x.2),← assoc]
  · by_cases hr : r.mark = true <;> simp [hs,hr,unit,assoc]

lemma keep_connect (x y : Site) (hx : keep r e x) (hy : keep s e y) :
    keep (r.join s) e (connect r x y) := by
  intro h he
  cases hr : r.mark
  · have hs : s.mark = true := by simpa [Area.join,hr] using h
    simpa [connect,hr] using hy hs he
  · simpa [connect,hr] using hx hr he

lemma connect_can {p : Site × Site → Prop} {q : Site → Prop}
    (d : r.Separate s) (h : Can V (cross (product w r) (product w s)) p a)
    (mem : ∀ x y, p (x,y) → q (connect r x y)) :
    Can V (product w (r.join s)) q a := by
  refine h.embed (fun z => connect r z.1 z.2) (fun _ => mem _ _) ?_ ?_
  · intro x y z _ _ _ t
    change _ ∧ _ at t
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · cases hr : r.mark
      · trivial
      · simpa [connect,Area.join,hr,markSpace] using t.1
    · intro i hi
      simpa [connect,sew,hi] using t.2 i (by rw [Area.bits_join]; exact Finset.mem_union_left _ hi)
    · cases hs : s.mark
      · trivial
      · have hr := d.2.resolve_right (by simp [hs])
        simpa [connect,Area.join,hr,hs,markSpace] using t.1
    · intro i hi
      simpa [connect,sew,Finset.disjoint_left.mp d.1.symm hi] using
        t.2 i (by rw [Area.bits_join]; exact Finset.mem_union_right _ hi)
  · intro x _
    have u : (markSpace (r.join s).mark).w (connect r x.1 x.2).1 =
        (markSpace r.mark).w x.1.1 * (markSpace s.mark).w x.2.1 := by
      rcases d.2 with hr|hs
      · simp [connect,Area.join,hr,markSpace]
      · cases hr : r.mark <;> simp [connect,Area.join,hr,hs,markSpace]
    have v : (space w (r.join s).bits).w (connect r x.1 x.2).2 =
        (space w r.bits).w x.1.2 * (space w s.bits).w x.2.2 := by
      simp only [space,Area.bits_join,connect,Finset.prod_union d.1]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [sew,hi]
      · exact Finset.prod_congr rfl fun i hi => by simp [sew,Finset.disjoint_left.mp d.1.symm hi]
    simp only [product,cross,u,v]
    ring

lemma Class.finish {cost : ℝ} (h : Costs V (product w r) cost)
    (ha : Class V w r e 0 a) (hb : Class V w r e 1 b) (hc : Class V w r e 2 c) :
    A V a b c ≤ cost := by
  have f {j : Sign} {x : ℝ} (p : Class V w r e j.val x) :
      Covers V (product w r) (name r) [j] x := by
    refine Can.weaken p fun y hy => ?_
    fin_cases j <;> exact hy.2
  exact h.bound (tri_cover (named w r) (by decide) (f (j := 0) ha)
    (f (j := 1) hb) (f (j := 2) hc))

lemma costs (V : Global Ω) (r : Area) {g : ℕ → ℝ}
    (h : ∀ i ∈ r.bits, Costs V (ground Target.signed (w i)) (g i)) :
    Costs V (product w r)
      ((if r.mark then Schedule.shellCost V 6 1 10 else 1) * ∏ i ∈ r.bits, g i) := by
  refine Costs.cross ?_ (space_cost _ h)
  cases r.mark
  · exact ⟨Binary.atom 1 zero_lt_one,(Binary.atom_price V _ _).le,fun _ => (),
      fun _ _ _ _ => trivial,fun _ => by simp [markSpace,Binary.atom,Weighted.atom]⟩
  · exact ground_cost V Schedule.shell (w := ![6,1,10,10])
      (by intro i; fin_cases i <;> norm_num) ⟨0,by norm_num⟩

end
end Shannon.AdmVal
