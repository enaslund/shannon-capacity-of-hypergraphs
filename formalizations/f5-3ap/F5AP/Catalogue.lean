module

public import F5AP.Field

/-!
# Checking ordered sums in small powers

Number the cells of a partition from zero. For fixed midpoint and
first endpoint cells there is at most one possible other endpoint cell.
This remains true under products, with mixed-radix indexing. The checks
use the indices only. All values below are values of actual sets.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {α β : Type} [AddCommMonoid α] [AddCommMonoid β]
  [Fintype α] [Fintype β]

structure Rules where
  n : ℕ
  price : ℕ → ℕ
  mate : ℕ → ℕ → ℕ

def Rules.prod (C D : Rules) : Rules where
  n := C.n * D.n
  price i := C.price (i / D.n) * D.price (i % D.n)
  mate i j :=
    let k := D.mate (i % D.n) (j % D.n)
    if k < D.n then C.mate (i/D.n) (j/D.n) * D.n + k else C.n * D.n

namespace Rules

variable (C : Rules)

def ok (l : List ℕ) : Bool := l.all (· < C.n)

def bits : List ℕ → ℕ
  | [] => 0
  | i::l => (1 <<< i) ||| bits l

def test (ys xs : List ℕ) (s : ℕ) :=
  ys.all fun i => xs.all fun j => !s.testBit (C.mate i j)

def peel (t : List ℕ) : List ℕ → Bool
  | [] => true
  | i::l => C.test [i] (i::l++t) (bits (l++t)) && peel t l

def amount (l : List ℕ) := (l.map C.price).sum

end Rules

open Rules

structure Catalogue (v : Global T) (A : Set α) where
  rule : Rules
  cell : ℕ → Set α
  sub : ∀ i < rule.n, cell i ⊆ A
  pays : ∀ i < rule.n, rule.price i ≤ val v (cell i)
  sound : ∀ i < rule.n, ∀ j < rule.n, ∀ k < rule.n,
    ∀ ⦃y x z⦄, y ∈ cell i → x ∈ cell j → z ∈ cell k → x + z = y + y → rule.mate i j = k

namespace Catalogue

variable {A : Set α} {B : Set β} (C : Catalogue v A) (D : Catalogue v B)

def prod : Catalogue v (A ×ˢ B) where
  rule := C.rule.prod D.rule
  cell i := C.cell (i / D.rule.n) ×ˢ D.cell (i % D.rule.n)
  sub i hi := by
    have h : 0 < D.rule.n := Nat.pos_of_ne_zero fun e => by simp [Rules.prod,e] at hi
    exact Set.prod_mono (C.sub _ ((Nat.div_lt_iff_lt_mul h).mpr hi))
      (D.sub _ (Nat.mod_lt _ h))
  pays i hi := by
    have h : 0 < D.rule.n := Nat.pos_of_ne_zero fun e => by simp [Rules.prod,e] at hi
    simp only [Rules.prod, Nat.cast_mul, val_prod]
    exact mul_le_mul (C.pays _ ((Nat.div_lt_iff_lt_mul h).mpr hi))
      (D.pays _ (Nat.mod_lt _ h)) (Nat.cast_nonneg _) (val_nonneg _ _)
  sound i hi j hj k hk y x z hy hx hz he := by
    have h : 0 < D.rule.n := Nat.pos_of_ne_zero fun e => by simp [Rules.prod,e] at hi
    have l := C.sound _ ((Nat.div_lt_iff_lt_mul h).mpr hi) _ ((Nat.div_lt_iff_lt_mul h).mpr hj)
      _ ((Nat.div_lt_iff_lt_mul h).mpr hk) hy.1 hx.1 hz.1 (congrArg Prod.fst he)
    have r := D.sound _ (Nat.mod_lt _ h) _ (Nat.mod_lt _ h) _ (Nat.mod_lt _ h)
      hy.2 hx.2 hz.2 (congrArg Prod.snd he)
    simp only [Rules.prod,r, l, ite_eq_left (Nat.mod_lt k h), Nat.div_add_mod']

def cells (l : List ℕ) : Set α := {x | ∃ i ∈ l, x ∈ C.cell i}

lemma append (l t : List ℕ) : C.cells (l ++ t) = C.cells l ∪ C.cells t := by
  ext; simp [cells, or_and_right, exists_or]

lemma cons (i : ℕ) (t : List ℕ) : C.cells (i::t) = C.cell i ∪ C.cells t := by
  ext; simp [cells, or_and_right, exists_or]

lemma fits {l} (h : C.rule.ok l = true) : C.cells l ⊆ A := by
  simp only [ok, List.all_eq_true, decide_eq_true_eq] at h
  rintro x ⟨i,hi,hx⟩
  exact C.sub _ (h i hi) hx

private lemma bit {l i} (h : i ∈ l) : (bits l).testBit i = true := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [bits,Nat.testBit_shiftLeft]
    · simp [bits,ih h]

lemma apart {ys xs zs} (hy : C.rule.ok ys = true) (hx : C.rule.ok xs = true) (hz : C.rule.ok zs = true)
    (h : C.rule.test ys xs (bits zs) = true) :
    Apart (C.cells ys) (C.cells xs) (C.cells zs) := by
  simp only [test, ok, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at *
  rintro y x z ⟨i,hi,yi⟩ ⟨j,hj,xj⟩ ⟨k,hk,zk⟩ e
  have s := h i hi j hj
  rw [C.sound i (hy i hi) j (hx j hj) k (hz k hk) yi xj zk e, bit hk] at s
  contradiction

lemma prepend {l t} {x : ℝ} (h : x ≤ val v (C.cells t))
    (hl : C.rule.ok l = true) (ht : C.rule.ok t = true) (hp : C.rule.peel t l = true) :
    ↑(C.rule.amount l) + x ≤ val v (C.cells (l++t)) := by
  induction l with
  | nil => simpa [amount] using h
  | cons i l ih =>
    rw [Rules.peel, Bool.and_eq_true] at hp
    have hh : C.rule.ok l = true := by simp [ok] at hl ⊢; exact hl.2
    have hi : i < C.rule.n := by simp [ok] at hl; exact hl.1
    have he := C.apart (ys := [i]) (xs := i::l++t) (zs := l++t)
      (by simp [ok,hi]) (by simp [ok, List.all_append,hi,show l.all (· < C.rule.n) = true from hh,
        show t.all (· < C.rule.n) = true from ht]) (by simp [ok, List.all_append,
        show l.all (· < C.rule.n) = true from hh,show t.all (· < C.rule.n) = true from ht]) hp.1
    rw [List.cons_append, C.cons, C.cons] at he
    have hn : C.cells [] = ∅ := by ext; simp [cells]
    rw [hn, Set.union_empty] at he
    rw [List.cons_append, C.cons, show C.rule.amount (i::l) = C.rule.price i + C.rule.amount l by simp [amount],
      Nat.cast_add, add_assoc]
    exact (add_le_add (C.pays i hi) (ih hh hp.2)).trans
      (val_add v (he.mono Set.Subset.rfl Set.subset_union_left Set.Subset.rfl)
        (he.mono Set.Subset.rfl Set.subset_union_right Set.Subset.rfl))

lemma block {l t} {x y : ℝ} (hl : C.rule.ok l = true) (ht : C.rule.ok t = true)
    (hs : C.rule.test l (l++t) (bits t) = true) (h : x ≤ val v (C.cells l))
    (g : y ≤ val v (C.cells t)) : x+y ≤ val v (C.cells (l++t)) := by
  have hu : C.rule.ok (l++t) = true := by rw [ok, List.all_append, Bool.and_eq_true]; exact ⟨hl,ht⟩
  have e := C.apart hl hu ht hs
  rw [append] at e ⊢
  exact (add_le_add h g).trans
    (val_add v (e.mono Set.Subset.rfl Set.subset_union_left Set.Subset.rfl)
      (e.mono Set.Subset.rfl Set.subset_union_right Set.Subset.rfl))

lemma amount_le {l} (hl : C.rule.ok l = true) (hp : C.rule.peel [] l = true) :
    ↑(C.rule.amount l) ≤ val v (C.cells l) := by
  simpa using C.prepend (val_nonneg v (C.cells [])) hl (by simp [ok]) hp

/-- An ordered sum with a certified value. -/
structure Bill (l : List ℕ) (x : ℝ) : Prop where
  ok : C.rule.ok l = true
  cost : x ≤ val v (C.cells l)

namespace Bill

variable {C} {l t : List ℕ} {x y : ℝ}

lemma total (h : C.Bill t x) : x ≤ val v A := h.cost.trans (val_mono v (C.fits h.ok))

lemma start (C : Catalogue v A) (l : List ℕ) (a : ℕ)
    (ho : C.rule.ok l = true ∧ C.rule.peel [] l = true ∧ C.rule.amount l = a) :
    C.Bill l a :=
  ⟨ho.1, ho.2.2 ▸ C.amount_le ho.1 ho.2.1⟩

lemma run (h : C.Bill t x) (l : List ℕ) (a : ℕ)
    (ho : C.rule.ok l = true ∧ C.rule.peel t l = true ∧ C.rule.amount l = a) :
    C.Bill (l++t) (a+x) := by
  refine ⟨?_,?_⟩
  · rw [Rules.ok, List.all_append, Bool.and_eq_true]
    exact ⟨ho.1,h.ok⟩
  rw [← ho.2.2]
  exact C.prepend h.cost ho.1 h.ok ho.2.1

lemma add (h : C.Bill t x) (l : List ℕ) (cost : y ≤ val v (C.cells l))
    (ho : C.rule.ok l = true ∧ C.rule.test l (l++t) (bits t) = true) :
    C.Bill (l++t) (y+x) := by
  refine ⟨?_, C.block ho.1 h.ok ho.2 cost h.cost⟩
  rw [Rules.ok, List.all_append, Bool.and_eq_true]
  exact ⟨ho.1,h.ok⟩

end Bill

end Catalogue
end Shannon.Five

/-!
## Reusing a small alphabet

A copy may have fewer progressions than the model. To transfer a
lower bound one only needs to reflect progressions back to the model.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {α : Type} [AddCommMonoid α] [Fintype α]
  {A : Set α}

def pointAt (l : List ℕ) (i : ℕ) := pt (l[i]?.getD 0)

lemma mem_pts_iff {l x} : x ∈ pts l ↔ ∃ i : Fin l.length, pointAt l i = x := by
  simp only [pts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k,h,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
    exact ⟨⟨i,hi⟩, by simp [pointAt, hi]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨l[i.val],List.getElem_mem i.isLt,by simp [pointAt]⟩

namespace Catalogue
open Rules

def single (v : Global T) (l : List ℕ) (f : ℕ → ℕ → ℕ)
    (h : ∀ i j k : Fin l.length, pointAt l j + pointAt l k = pointAt l i + pointAt l i →
      f i j = k.val) : Catalogue v (pts l) where
  rule := ⟨l.length,fun _ => 1,f⟩
  cell i := {pointAt l i}
  sub i hi := Set.singleton_subset_iff.mpr (mem_pts_iff.mpr ⟨⟨i,hi⟩,rfl⟩)
  pays i _ := by rw [Nat.cast_one]; exact one_le_val v (Set.mem_singleton _)
  sound := by
    rintro i hi j hj k hk _ _ _ rfl rfl rfl
    exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩

variable (C : Catalogue v A)

def _root_.Shannon.Five.Rules.positive (C : Rules) (l : List ℕ) := l.all (fun i => 0 < C.price i)

lemma copy (l : List ℕ) (r : List ℕ) (len : r.length = l.length)
    (hs : C.rule.ok r = true) (hw : C.rule.positive r = true)
    (h : ∀ i j k : Fin l.length,
      C.rule.mate (r[i.val]?.getD 0) (r[j.val]?.getD 0) = r[k.val]?.getD 0 →
      pointAt l j + pointAt l k = pointAt l i + pointAt l i) :
    val v (pts l) ≤ val v (C.cells r) := by
  classical
  have mem (i : Fin l.length) : r[i.val]?.getD 0 ∈ r := by
    have hi : i.val < r.length := len.symm ▸ i.isLt
    simp [hi,List.getElem_mem]
  simp only [ok,Rules.positive,List.all_eq_true,decide_eq_true_eq] at hs hw
  have pos (i : Fin l.length) : (C.cell (r[i.val]?.getD 0)).Nonempty := by
    by_contra hn
    have p := C.pays _ (hs _ (mem i))
    rw [Set.not_nonempty_iff_eq_empty.mp hn, val_empty] at p
    exact (not_lt_of_ge p) (Nat.cast_pos.mpr (hw _ (mem i)))
  choose g hg using pos
  have f (x : Tri) (hx : x ∈ pts l) := mem_pts_iff.mp hx
  choose idx he using f
  let m (x : Tri) := if hx : x ∈ pts l then g (idx x hx) else 0
  have im (x) (hx : x ∈ pts l) : m x = g (idx x hx) := dite_eq_left hx
  have ind (x) (hx : x ∈ pts l) : m x ∈ C.cell (r[(idx x hx).val]?.getD 0) := by
    rw [im _ hx]
    exact hg _
  by_cases hl : (pts l).Nonempty
  · have good (x) (hx : x ∈ pts l) : m x ∈ C.cells r := ⟨_,mem _,ind x hx⟩
    have hr : (C.cells r).Nonempty := ⟨_,good _ hl.choose_spec⟩
    rw [val, dite_eq_left hl, val, dite_eq_left hr]
    refine v.transport _ _ ⟨fun x => ⟨_,good x.val x.property⟩, ?_,fun _ => rfl⟩
    intro x y z eq
    have q := h (idx _ y.property) (idx _ x.property) (idx _ z.property)
      (C.sound _ (hs _ (mem _)) _ (hs _ (mem _)) _ (hs _ (mem _))
        (ind _ y.property) (ind _ x.property) (ind _ z.property) eq)
    rw [he,he,he] at q
    exact q
  rw [val, dite_eq_right hl]
  exact val_nonneg _ _

/-- Group some entries into new cells. A nonzero entry of the
new relation table must cover every compatible old triple. -/
def group {n : ℕ} (l : ℕ → List ℕ) (f : ℕ → ℕ → ℕ)
    (good : ∀ i : Fin n, C.rule.ok (l i) = true ∧ C.rule.peel [] (l i) = true)
    (sound : ∀ i j k : Fin n, f i j ≠ k.val →
      C.rule.test (l i) (l j) (bits (l k)) = true) :
    Catalogue v (C.cells ((List.range n).flatMap l)) where
  rule := ⟨n, fun i => C.rule.amount (l i), f⟩
  cell i := C.cells (l i)
  sub i hi := by
    rintro x ⟨a,ha,hx⟩
    exact ⟨a,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,ha⟩,hx⟩
  pays i hi := C.amount_le (good ⟨i,hi⟩).1 (good ⟨i,hi⟩).2
  sound i hi j hj k hk _ _ _ hy hx hz eq := by
    by_contra hn
    exact C.apart (good ⟨i,hi⟩).1 (good ⟨j,hj⟩).1 (good ⟨k,hk⟩).1
      (sound ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ hn) hy hx hz eq

lemma group_all {n : ℕ} {l : ℕ → List ℕ} {f g h} :
    val v (C.cells ((List.range n).flatMap l)) ≤
      val v ((C.group (n := n) l f g h).cells (List.range n)) := by
  apply val_mono
  rintro _ ⟨i,hi,hx⟩
  obtain ⟨j,hj,hi⟩ := List.mem_flatMap.mp hi
  exact ⟨j,hj,i,hi,hx⟩

variable {β : Type} [AddCommMonoid β] [Fintype β] {B : Set β}
  (D : Catalogue v B) {t : List ℕ} {x : ℝ}

lemma row (i : ℕ) (hi : i < C.rule.n) (ht : D.rule.ok t = true) (h : x ≤ val v (D.cells t)) :
    ↑(C.rule.price i) * x ≤ val v ((C.prod D).cells (t.map (i*D.rule.n + ·))) := by
  refine le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (C.pays i hi) (val_nonneg _ _)) ?_
  rw [← val_prod]
  apply val_mono
  simp only [ok, List.all_eq_true, decide_eq_true_eq] at ht
  rintro y ⟨hy,j,hj,ht'⟩
  refine ⟨_,List.mem_map_of_mem hj,?_⟩
  have hj' := ht j hj
  have hn := (Nat.zero_le _).trans_lt hj'
  change y.1 ∈ C.cell ((i*D.rule.n+j)/D.rule.n) ∧ y.2 ∈ D.cell ((i*D.rule.n+j)%D.rule.n)
  rw [Nat.add_comm (i*D.rule.n), Nat.add_mul_div_right _ _ hn]
  simpa [Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj'] using And.intro hy ht'

lemma col (i : ℕ) (hi : i < D.rule.n) (h : x ≤ val v (C.cells t)) :
    x * ↑(D.rule.price i) ≤ val v ((C.prod D).cells (t.map fun j => j*D.rule.n+i)) := by
  refine le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (D.pays i hi) (val_nonneg _ _)) ?_
  rw [← val_prod]
  apply val_mono
  rintro y ⟨⟨j,hj,ht'⟩,hy⟩
  refine ⟨_,List.mem_map_of_mem hj,?_⟩
  have hn := (Nat.zero_le _).trans_lt hi
  change y.1 ∈ C.cell ((j*D.rule.n+i)/D.rule.n) ∧ y.2 ∈ D.cell ((j*D.rule.n+i)%D.rule.n)
  rw [Nat.add_comm (j*D.rule.n), Nat.add_mul_div_right _ _ hn]
  simpa [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi] using And.intro ht' hy


lemma takeRow (i a : ℕ) (l : List ℕ) (h : x ≤ val v (D.cells t))
    (ht : i < C.rule.n ∧ C.rule.price i = a ∧ D.rule.ok t = true ∧
      t.map (i*D.rule.n+·) = l) : ↑a * x ≤ val v ((C.prod D).cells l) := by
  obtain ⟨hi,rfl,ho,rfl⟩ := ht
  exact C.row D i hi ho h

lemma takeCol (i a : ℕ) (l : List ℕ) (h : x ≤ val v (C.cells t))
    (ht : i < D.rule.n ∧ D.rule.price i = a ∧
      t.map (fun j => j*D.rule.n+i) = l) : x * ↑a ≤ val v ((C.prod D).cells l) := by
  obtain ⟨hi,rfl,rfl⟩ := ht
  exact C.col D i hi h

end Catalogue
end Shannon.Five
