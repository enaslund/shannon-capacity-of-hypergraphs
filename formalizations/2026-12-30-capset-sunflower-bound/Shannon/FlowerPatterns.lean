module

public import Shannon.FlowerExclusion

@[expose] public section

/-!
# Checking all forbidden patterns at a gate

The table lists unordered triples, with repetitions. We verify
exhaustiveness on each finite alphabet. The exclusion certificates
then need to be checked in only one ordering.
-/

namespace Shannon.Flower.Wide.Product
open Parity

inductive Gate
  | sum
  | form (kind : Kind)

abbrev Triple := ℕ × ℕ × ℕ

namespace Gate

def last : Gate → ℕ
  | .sum => 1
  | .form g => g.last

abbrev Index (g : Gate) := Fin (g.last+1)

def permits : (g : Gate) → Weak g.Index
  | .sum => Region.split false
  | .form g => g.model.H

instance (g : Gate) : ∀ i j k, Decidable (g.permits i j k) := by
  cases g with
  | sum =>
    change ∀ i j k : Fin 2, Decidable (Region.split false i j k)
    unfold Region.split
    simp
    infer_instance
  | form g => exact decidableReading g

def banned : Gate → List Triple
  | .sum => [(0,0,1),(0,1,1)]
  | .form .bin => [(0,1,1)]
  | .form .tri => [(0,0,1),(0,0,2),(0,1,2)]
  | .form .corner =>
    [(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,3)]
  | .form .shell => [(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,2,2),(1,3,3)]
  | .form .line => [(0,0,1),(0,0,2),(0,1,1),(1,1,2)]
  | .form .trit => [(0,0,1),(0,0,2),(0,1,1),(0,2,2),(1,1,2),(1,2,2)]

def orderings (i j k : ℕ) : List Triple :=
  [(i,j,k),(j,k,i),(k,i,j),(j,i,k),(i,k,j),(k,j,i)]

lemma exhaustive (g : Gate) : ∀ i j k, g.permits i j k ∨
    ∃ t ∈ g.banned, t ∈ orderings i j k := by
  cases g with
  | sum => decide +kernel
  | form g => cases g <;> decide +kernel

def overlay : Family → Family → Family
  | .empty, a | a, .empty => a
  | a, c => a.union c

lemma covers {a b : Family} {x : Word} (h : a.Has x ∨ b.Has x) :
    (overlay a b).Has x := by
  unfold overlay
  split
  · rcases h with e|e
    · exact False.elim e
    · exact e
  · rcases h with e|e
    · exact e
    · exact False.elim e
  · exact h

def join (g : Gate) (a : ℕ → Family) :=
  collect overlay g.last fun i => a i

lemma member {g : Gate} {a : ℕ → Family} {x : Word} (i : g.Index) (e : (a i).Has x) :
    (g.join a).Has x := by
  have h (n : ℕ) (f : Fin (n+1) → Family) (j : Fin (n+1)) :
      (f j).Has x → (collect overlay n f).Has x := by
    induction n with
    | zero => rw [Fin.eq_zero j]; exact id
    | succ n ih =>
      rw [collect]
      refine Fin.lastCases ?_ (fun k hk => ?_) j
      · exact fun hu => covers (.inr hu)
      · exact covers (.inl (ih _ k hk))
  exact h g.last _ i e

def excludes (q : Shape) (a : ℕ → Family) (t : Triple) :=
  ∀ x y z, (a t.1).Has x → (a t.2.1).Has y → (a t.2.2).Has z → Reading q x y z → False

def verify (q : Shape) (a : ℕ → Family) (code : ℕ) (t : Triple) : ℕ :=
  match a t.1, a t.2.1, a t.2.2 with
  | .empty, _, _ | _, .empty, _ | _, _, .empty => code
  | u, v, w => Family.test q 128 u v w code

variable {q : Shape} {a : ℕ → Family} {code : ℕ}

private lemma verify_ok {t : Triple} (h : verify q a code t ≠ 0) :
    code ≠ 0 ∧ excludes q a t := by
  unfold verify at h
  split at h
  · exact ⟨h,fun _ _ _ hx _ _ _ => by rw [show a t.1 = .empty by assumption] at hx; exact hx⟩
  · exact ⟨h,fun _ _ _ _ hy _ _ => by rw [show a t.2.1 = .empty by assumption] at hy; exact hy⟩
  · exact ⟨h,fun _ _ _ _ _ hz _ => by rw [show a t.2.2 = .empty by assumption] at hz; exact hz⟩
  · exact ⟨Family.nonzero h,fun _ _ _ => Family.test_ok h⟩

private lemma verify_all {ts : List Triple} (h : ts.foldl (verify q a) code ≠ 0) :
    code ≠ 0 ∧ ∀ t ∈ ts, excludes q a t := by
  induction ts generalizing code with
  | nil => exact ⟨h,fun _ ht => by cases ht⟩
  | cons t ts ih =>
    obtain ⟨u,v⟩ := ih (code := verify q a code t) h
    obtain ⟨w,f⟩ := verify_ok u
    refine ⟨w,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl|e
    · exact f
    · exact v _ e

def accepts (q : Shape) (g : Gate) (a : ℕ → Family) (code : ℕ) : Bool :=
  g.banned.foldl (verify q a) code != 0

theorem projects {g : Gate} (h : g.accepts q a code = true) (i j k : g.Index)
    (x y z : Word) (hx : (a i).Has x) (hy : (a j).Has y) (hz : (a k).Has z)
    (r : Reading q x y z) : g.permits i j k := by
  have u := (verify_all (q := q) (a := a) (ts := g.banned)
    (code := code) (bne_iff_ne.mp h)).2
  rcases g.exhaustive i j k with e|⟨t,ht,e⟩
  · exact e
  have v := u t ht
  simp only [orderings,List.mem_cons,List.not_mem_nil,or_false] at e
  exfalso
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact v x y z hx hy hz r
  · exact v y z x hy hz hx r.cycle
  · exact v z x y hz hx hy r.cycle.cycle
  · exact v y x z hy hx hz r.swap
  · exact v x z y hx hz hy r.swap.cycle
  · exact v z y x hz hy hx r.swap.cycle.cycle

end Gate
end Shannon.Flower.Wide.Product
