module

public import Shannon.AdmBook

@[expose] public section

/-!
# Appending contacts on the four-letter even class

The first three entries and the signed and directional slots retain their
original indices. A four-letter reference uses a separate index into the
tail of the same log-price vector. Each positive coordinate has a certified
lower bound from its mass fraction. As with signed lookups, a reference
must match both the frequency and the coordinate before use.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit

deriving instance DecidableEq for Four

abbrev Quad := Four ℕ
abbrev EvenSlot := Quad × Corner

def total (q : Quad) := q.a + q.b + q.c + q.d

structure EvenRef where
  p : Quad
  index : Four ℕ

structure EvenTable where
  slots : ℕ → EvenSlot
  quads : ℕ → EvenRef

/-- A relative mass of at least 10⁻⁹ keeps the new log displacement within
the radius 30, even at the extreme anchors. -/
def EvenTable.key (t : EvenTable) (k : ℕ) : Option EvenSlot :=
  let r := t.slots k
  if 0 < total r.1 ∧ total r.1 ≤ 10^9 * r.1.vec r.2 then some r else none

lemma EvenTable.safe {t : EvenTable} {k : ℕ} {r : EvenSlot} (h : t.key k = some r) :
    0 < total r.1 ∧ total r.1 ≤ 10^9 * r.1.vec r.2 := by
  simp only [key] at h
  split at h
  next e => exact (Option.some.inj h : t.slots k = r) ▸ e
  · contradiction

abbrev PlusFamily := Quad → Corner → ℝ

noncomputable section

def prob (q : Quad) (i : Corner) := (q.vec i:ℝ) / total q

def Fixed (V : Global adm) (g : PlusFamily) :=
  ∀ q, 0 < total q → Contact (evenModel.price V) (prob q) (g q)

lemma even_family (V : Global adm) : ∃ g, Fixed V g := by
  have laws : ContactLaws (evenModel.price V) :=
    ⟨fun _ hx i => (half_le_self (hx i)).trans (evenModel.lower V _ _),
      fun _ => evenModel.upper V,
      fun _ _ _ _ _ hu hv ha hb h => evenModel.mix V hu hv ha hb h⟩
  have build (q : Quad) : ∃ x, 0 < total q → Contact (evenModel.price V) (prob q) x := by
    by_cases h : 0 < total q
    · have hs : ∑ i, prob q i = 1 := by
        rw [show (∑ i, prob q i) = (total q:ℝ) / total q by
          simp [prob,Four.vec,total,Fin.sum_univ_succ,add_div,add_assoc]]
        exact div_self (Nat.cast_pos.mpr h).ne'
      obtain ⟨x,hx⟩ := laws.exists_contact (fun i => by unfold prob; positivity) hs
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun k => False.elim (h k)⟩
  choose g hg using build
  exact ⟨g,hg⟩

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family} {g : PlusFamily}
    {t : EvenTable}

def EvenTable.values (t : EvenTable) (s : Book) (g : PlusFamily) (i : ℕ) :=
  ((t.key (i-(s.size+3))).map fun r => g r.1 r.2).getD 1

lemma EvenTable.range (hg : Fixed V g) {p : Quad} {i : Corner} {k : ℕ} (hr : t.key k = some (p,i)) :
    g p i ∈ Set.Icc (1/10^9:ℝ) 1 ∧ (p.vec i:ℝ) / total p ≤ g p i := by
  obtain ⟨ht,hi⟩ := EvenTable.safe hr
  have hx := hg p ht
  have hp : (1:ℝ) / 10^9 ≤ prob p i := by
    rw [prob,div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr ht),one_mul,mul_comm]
    exact_mod_cast hi
  exact ⟨⟨hp.trans (hx.le i),(evenModel.lower V (g p) i).trans hx.unit.le⟩,hx.le i⟩

lemma EvenTable.limits (hg : Fixed V g) (t : EvenTable) (s : Book) (i : ℕ) :
    t.values s g i ∈ Set.Icc (1/10^9:ℝ) 1 := by
  unfold EvenTable.values
  cases he : (t.key (i-(s.size+3))) with
  | none => norm_num
  | some r => exact (EvenTable.range hg he).1

/-- Additional values occupy only the tail. Signed and directional
comparisons therefore continue to use the very same bounded vector. -/
structure Live.Corners (_h : Live V s y f) (t : EvenTable) (g : PlusFamily) : Prop where
  hg : Fixed V g
  eq : ∀ k, y (2*(s.size+3+k)) = offset s (t.values s g) (s.size+3+k)

lemma Live.Corners.change {z : ℕ → ℝ} {h : Live V s y f} (c : h.Corners t g)
    (e : Reverse.Agrees y z) : (h.change e).Corners t g :=
  ⟨c.hg,fun k => (e _).trans (c.eq k)⟩

theorem joint_live (V : Global adm) (s : Book) (t : EvenTable) :
    ∃ y f g, ∃ h : Live V s y f, h.Corners t g ∧ ∀ i k, Reverse.row y i k = 0 := by
  obtain ⟨f,hf⟩ := contact_family V
  obtain ⟨g,hg⟩ := even_family V
  have hz : Tangent.Bounded (offset s (t.values s g)) := by
    intro i
    exact Tangent.log_gap (EvenTable.limits hg t s i) (reference s i) (by norm_num)
      (by norm_num [Tangent.radius])
  refine ⟨_,f,g,Live.extend s hf hz,⟨hg,fun k => ?_⟩,interleave_zero _⟩
  rw [interleave_even]
  exact ite_eq_right (by omega)

lemma Live.evenSlot (h : Live V s y f) (c : h.Corners t g)
    {k : ℕ} {p : Quad} {i : Corner} (hs : t.key k = some (p,i)) :
    OK y (atVar s.hints (s.size+3+k)) (g p i) ∧
    OK y (atInv s.hints (s.size+3+k)) (g p i)⁻¹ := by
  have he : t.values s g (s.size+3+k) = g p i := by
    simp [EvenTable.values,hs]
  have hp : 0 < t.values s g (s.size+3+k) :=
    lt_of_lt_of_le (by norm_num) (EvenTable.limits c.hg t s _).1
  rw [← he]
  exact s.input _ hp (c.eq k)

end
end Shannon.Adm.Partition
