module

public import Shannon.Fixed.Contraction
public import Shannon.Fixed.Random
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Data.Prod.Lex

@[expose] public section

/-! # Opposite priorities for the two endpoints

The endpoint labels have opposite priorities, so the only common label
in their initial segments is the chosen one. Within a label all three
words have the same lexicographic priority. A coordinatewise lower
bound on their sum then forces all three words.
-/

namespace Shannon.Dyad
noncomputable section
open Finset

variable {m n : ℕ} {B : Type}

abbrev Index (B : Type) (m n : ℕ) := B × Word m n

def score (a : Word m n) := toLex (fun i => (a i).val)

lemma score_unique {a b c x y z : Word m n}
    (ha : score x ≤ score a) (hb : score y ≤ score b) (hc : score z ≤ score c)
    (h : ∀ i, (a i).val+(b i).val+(c i).val ≤ (x i).val+(y i).val+(z i).val) :
    x = a ∧ y = b ∧ z = c := by
  have he : score a + score b + score c ≤ score x + score y + score z :=
    Pi.toLex_monotone (show (fun i => (a i).val+(b i).val+(c i).val) ≤
      (fun i => (x i).val+(y i).val+(z i).val) from h)
  have hi : Function.Injective (score (m := m) (n := n)) :=
    fun _ _ e => funext fun i => Fin.ext (congrFun (congrArg ofLex e) i)
  refine ⟨hi (ha.eq_or_lt.resolve_right fun e => ?_),hi (hb.eq_or_lt.resolve_right fun e => ?_),
    hi (hc.eq_or_lt.resolve_right fun e => ?_)⟩
  · exact he.not_gt (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le e hb) hc)
  · exact he.not_gt (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt ha e) hc)
  · exact he.not_gt (add_lt_add_of_le_of_lt (add_le_add ha hb) e)

variable [Fintype B]

def position (u : B) : ℤ := ((Fintype.equivFin B u).val : ℤ)

lemma position_inj : Function.Injective (position (B := B)) :=
  fun _ _ h => (Fintype.equivFin B).injective (Fin.ext (Int.ofNat_inj.mp h))

def front (w : Index B m n) : ℤ ×ₗ Lex (Fin n → ℕ) := toLex (position w.1,score w.2)
def back (w : Index B m n) : ℤ ×ₗ Lex (Fin n → ℕ) := toLex (-position w.1,score w.2)

lemma first_only {i j : B} {a b c : Word m n} {x y z : Index B m n}
    (ha : front x ≤ front (i,a)) (hb : back y ≤ back (i,b))
    (hc : front z ≤ front (j,c)) (hxy : x.1 = y.1) (hz : z.1 = j)
    (he : ∀ l, (a l).val+(b l).val+(c l).val ≤ (x.2 l).val+(y.2 l).val+(z.2 l).val) :
    x = (i,a) ∧ y = (i,b) ∧ z = (j,c) := by
  simp only [front,back,Prod.Lex.toLex_le_toLex'] at ha hb hc
  have e : position x.1 = position i := le_antisymm ha.1
    (by rw [hxy]; exact neg_le_neg_iff.mp hb.1)
  obtain ⟨p,q,r⟩ := score_unique (ha.2 e) (hb.2 (by rw [← hxy,e])) (hc.2 (by rw [hz])) he
  exact ⟨Prod.ext (position_inj e) p,Prod.ext (hxy.symm.trans (position_inj e)) q,Prod.ext hz r⟩

end
end Shannon.Dyad
