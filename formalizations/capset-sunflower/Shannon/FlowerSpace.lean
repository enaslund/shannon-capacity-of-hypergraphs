module

public import Shannon.FlowerPatterns
public import Shannon.FlowerSquare

@[expose] public section

/-!
# Lower prices for described families

All factors are normalized so that the blank has weight one. This
allows products on different subsets of sites to be compared without
changing the carrier. The test for a multiplication checks that the
two families use disjoint sets of nonblank positions.
-/

namespace Shannon.Flower.Wide.Product
open Parity Tensor Region

structure Space (q : Shape) where
  size : ℕ
  mass : ℕ → Fin 4 → ℝ
  blank : ∀ i, mass i 0 = 1

variable {b : Book} {q : Shape} {M : Panel b} {D : Space q} {a c : Family}
  {p r : Quote} {i : ℕ}

noncomputable def Space.host (D : Space q) : Host Word :=
  ⟨Reading q, fun x => ∏ i ∈ Finset.range D.size, D.mass i (x i)⟩

abbrev Pays (M : Panel b) (D : Space q) (a : Family) (p : Quote) :=
  Paid M D.host a.Has p

lemma Pays.empty : Pays M D .empty .idle := Paid.empty

lemma Pays.unit : Pays M D .unit 1 := by
  refine ⟨1, Can.point (x := fun _ => 0) rfl zero_le_one ?_, M.one⟩
  simp [Space.host, D.blank]

lemma Pays.single {d : Fin 4} (hi : i < D.size) (h : M.L p (D.mass i d)) :
    Pays M D (.single i d) p := by
  refine ⟨_, Can.point (x := letter i d) rfl h.nonneg ?_, h⟩
  have j (k) : D.mass k (letter i d k) = if i = k then D.mass k d else 1 := by
    by_cases e : i = k <;> simp [letter, e, D.blank]
  simp [Space.host, j, hi]

def free (q : Shape) (a c : Family) :=
  (a.info q).live &&& (c.info q).live = 0

instance (q a c) : Decidable (free q a c) := by unfold free; infer_instance

private lemma disjoint (h : free q a c) (i : ℕ) :
    (∀ x, a.Has x → x i = 0) ∨ (∀ y, c.Has y → y i = 0) := by
  by_cases e : (a.info q).live.testBit i = true
  · right
    intro y hy
    by_contra f
    have k : ((a.info q).live &&& (c.info q).live).testBit i = true := by
      rw [Nat.testBit_and, e, (Family.facts q hy i).1 f]
      rfl
    rw [show _ = 0 from h] at k
    simp at k
  · exact .inl fun x hx => by_contra fun d => e ((Family.facts q hx i).1 d)

private lemma apart (h : free q a c) {x y} (hx : a.Has x) (hy : c.Has y) :
    Apart x y :=
  fun i => (disjoint h i).imp (· x hx) (· y hy)

private lemma restrict (h : free q a c) {x y z u v w : Word}
    (ax : a.Has x) (ay : a.Has y) (az : a.Has z)
    (cu : c.Has u) (cv : c.Has v) (cw : c.Has w)
    (r : Reading q (merge x u) (merge y v) (merge z w)) :
    Reading q x y z ∧ Reading q u v w := by
  have diag (i : ℕ) : relation (q i) 0 0 0 := (q i).model.diag _
  constructor <;> intro i <;> specialize r i <;> rcases disjoint h i with l|l
  · rw [l _ ax, l _ ay, l _ az]
    exact diag _
  · have same (a b : Fin 4) (e : b = 0) : (if a = 0 then b else a) = a := by
      split <;> simp_all only
    simpa only [merge, same _ _ (l _ cu), same _ _ (l _ cv), same _ _ (l _ cw)] using r
  · simpa only [merge, l _ ax, l _ ay, l _ az, ↓reduceIte] using r
  · rw [l _ cu, l _ cv, l _ cw]
    exact diag _

lemma Pays.cross (u : Pays M D a p) (v : Pays M D c r) (h : free q a c) :
    Pays M D (a.cross c) (p * r) := by
  obtain ⟨s, hs, ep⟩ := u
  obtain ⟨t, ht, er⟩ := v
  refine ⟨_, hs.mul ht merge ?_ (fun _ _ _ _ _ _ => restrict h) ?_, ep.mul er⟩
  · intro x y hx hy
    exact ⟨x, y, hx, hy, apart h hx hy, rfl⟩
  intro x y hx hy
  simp only [Space.host, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases apart h hx hy i with e|e
  · simp [merge, e, D.blank]
  · by_cases f : x i = 0 <;> simp [merge, e, f, D.blank]

lemma Pays.sum (u : Pays M D a p) (v : Pays M D c r)
    (h : ∀ i j k : Fin 2, ∀ x y z, ![a.Has, c.Has] i x → ![a.Has, c.Has] j y →
      ![a.Has, c.Has] k z → Reading q x y z → Region.split false i j k) :
    Pays M D (a.union c) (p + r) := by
  obtain ⟨s, hs, ep⟩ := u
  obtain ⟨t, ht, er⟩ := v
  refine ⟨_, ?_, ep.add er⟩
  rcases hs with e|hs
  · rw [e, zero_add]
    exact ht.weaken (fun _ => Or.inr)
  rcases ht with e|ht
  · rw [e, add_zero]
    exact Can.weaken (Or.inr hs) (fun _ => Or.inl)
  exact Or.inr (Region.pair (s := false) hs ht (fun _ => Or.inl) (fun _ => Or.inr) h)

def Gate.price (b : Book) (k : ℕ) (v : ℕ → Quote) : Gate → Quote
  | .sum => v 0 + v 1
  | .form g =>
    if g = .trit ∧ side k then b.triangle (k / 2) (v 0) (v 1) (v 2)
    else b.form g k fun i => v i

lemma Pays.gate (g : Gate) (f : ℕ → Family) (v : ℕ → Quote) (k : ℕ)
    (u : ∀ i, Pays M D (f i) (v i)) {code : ℕ} (h : g.accepts q f code = true) :
    Pays M D (g.join f) (g.price b k v) := by
  cases g with
  | sum =>
    refine Paid.weaken (Pays.sum (u 0) (u 1) ?_) ?_
    · have e (i : Fin 2) : ![(f 0).Has, (f 1).Has] i = (f i).Has := by
        fin_cases i <;> rfl
      simp only [e]
      exact Gate.projects h
    intro x h'
    exact Gate.covers (a := f 0) (b := f 1) h'
  | form g =>
    choose w a p using fun i => u i
    refine ⟨_, Can.gate g.model (P := fun i => (f i.val).Has) (w := fun i => w i.val)
      (fun _ => a _) (fun i _ => Gate.member (g := .form g) i)
      (Gate.projects h), ?_⟩
    rw [Gate.price]
    split
    next e =>
      obtain ⟨rfl, _⟩ := e
      have he : (fun j : Fin 3 => w j.val) = ![w 0, w 1, w 2] := by
        funext i
        fin_cases i <;> rfl
      change M.L _ (Target.ternary.price M.V (fun j : Fin 3 => w j.val))
      rw [he]
      exact M.triangle _ (p 0) (p 1) (p 2)
    · exact M.form g k (fun i => p i.val)

lemma delta_extend (M : Panel b) (u : ℝ) : (M.extend u).delta = M.delta.push u := by
  have e : (M.extend u).coord = M.coord := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
  unfold Panel.delta
  rw [e]
  rfl

lemma Pays.extend (h : Pays M D a p) (u : ℝ) : Pays (M.extend u) D a p := by
  obtain ⟨v, hv, ep⟩ := h
  exact ⟨v, hv, by rw [Panel.L, delta_extend]; exact ep.extend u⟩

lemma Pays.save (h : Pays M D a p) :
    ∃ u, Pays (M.extend u) D a (p.save M.level) ∧
      ∀ n, (p.receipt M.level n).Sound (M.extend u).delta 0 := by
  obtain ⟨v, hv, ep⟩ := h
  obtain ⟨l, r⟩ := ep.save
  exact ⟨Real.log v, ⟨v, hv, by rw [Panel.L, delta_extend]; exact l⟩, fun n =>
    by rw [delta_extend]; exact r n⟩

end Shannon.Flower.Wide.Product
