module

public import Shannon.AdmCylinder
public import Shannon.AdmDirections

@[expose] public section

/-!
# Two estimates through a vertex of the even class

Both decompositions give coefficient one on the first letter. This
allows the form to be used in the differential inequality.
-/

namespace Shannon.Adm.Partition

open Tensor Region

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

def Four.flip {α : Type} (x : Four α) : Four α := ⟨x.b,x.a,x.c,x.d⟩
def Four.vec {α : Type} (x : Four α) : Corner → α := ![x.a,x.b,x.c,x.d]
def vec {α : Type} (x : Tr α) : Sign → α := ![x.a,x.b,x.c]

def Minor (V : Global adm) (q : Four ℝ) : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    q.a*a + q.b*b + q.c*c + q.d*d ≤ K V a b c d

def Through (V : Global adm) (r : Tr ℝ) : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    a + r.a*b + r.b*c + r.c*d ≤ K V a b c d

def Touch (V : Global adm) (x f : Tr ℝ) : Prop :=
  unit V (vec x) ∧ Lower V f ∧ f.a*x.a + f.b*x.b + f.c*x.c = 1

def Rate (V : Global adm) (α β : ℝ) :=
  ∀ b c, 0 ≤ b → 0 ≤ c → α*b+β*c ≤ direction V ![b,c]

variable {V : Global adm} {p q : Four ℝ} {x f r : Tr ℝ}

lemma Minor.flip (h : Minor V q) : Minor V q.flip := by
  intro a b c d ha hb hc hd
  rw [K_swap]
  simpa only [Four.flip,add_comm (q.a*b)] using h b a c d hb ha hc hd

lemma Minor.face (h : Minor V q) : Lower V ⟨q.a,q.c,q.d⟩ := by
  intro a b c ha hb hc
  simpa only [mul_zero,add_zero] using
    (h a 0 b c ha.le le_rfl hb.le hc.le).trans (K_face V ha)

lemma Through.minor (h : Through V r) : Minor V ⟨1,r.a,r.b,r.c⟩ := by
  intro a b c d ha hb hc hd
  simpa only [one_mul] using h a b c d ha hb hc hd

lemma Rate.add {α β : ℝ} (h : Rate V α β) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : a + (α*b + β*c) ≤ A V a b c :=
  le_sub_iff_add_le'.mp ((h b c hb hc).trans (dir_le V _ ha))

lemma base_unit (V : Global adm) : unit V ![1,0,0] := by
  have h : Nonneg ![(1:ℝ),0,0] := by intro i; fin_cases i <;> norm_num
  exact ⟨h,((Target.signed.upper V h).trans (by simp [Fin.sum_univ_succ])).antisymm
    (Target.signed.lower V ![1,0,0] 0)⟩

lemma S_est (V : Global adm) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b + lam V*a ≤ S V a b :=
  (endpointLaws V).sun_estimate _ _ ha hb

private def cornerSet (i : ℕ) := [Fin.ofNat 4 i]
private def kCheck (t : Tree) := t.check cornerSet evenRel
private lemma kPrice {w : Corner → ℝ} {t : Tree} (h : Nonneg w) (e : kCheck t = true) :
    t.run (exactPrices V) (fun i => w (Fin.ofNat 4 i)) ≤ evenModel.price V w := by
  by_cases hp : ∃ i, 0 < w i
  · apply (ground_cost V evenModel h hp).bound
    exact Tree.sound _ evenRel (exact_honest V) (ground_project evenModel w)
      (fun i => singleton _ evenModel h _) t e
  · push Not at hp
    rw [Tree.zero (exact_honest V) (fun i => (hp _).antisymm (h _))]
    exact evenModel.nonneg V _

open Shannon.Adm.Partition.Tree

lemma through_zero (V : Global adm) :
    Through V ⟨1,0,lam V⟩ := by
  intro a b c d ha hb hc hd
  have e : S V d (a+b) ≤ K V a b c d :=
    kPrice (w := ![a,b,c,d]) (t := pair true 0 (leaf 3) (pair false 0 (leaf 0) (leaf 1)))
      (by intro i; fin_cases i <;> assumption) (by decide)
  simpa using (S_est V hd (add_nonneg ha hb)).trans e

lemma through_one {α β : ℝ}
    (hα : 0 ≤ α) (hr : Rate V α β)
    (h : Lower V f) (h₁ : 0 ≤ f.a) (h₂ : 0 ≤ f.b) (h₃ : 0 ≤ f.c) :
    Through V ⟨α*f.a,α*f.b,β⟩ := by
  intro a b c d ha hb hc hd
  have e : A V a (S V c b) d ≤ K V a b c d :=
    kPrice (w := ![a,b,c,d]) (t := tri 0 (leaf 0) (pair true 0 (leaf 2) (leaf 1)) (leaf 3))
      (by intro i; fin_cases i <;> assumption) (by decide)
  have u := hr.add ha (show 0 ≤ S V c b from Target.ordered.nonneg V _) hd
  have v := mul_le_mul_of_nonneg_left (h.binary h₁ h₂ h₃ hc hb) hα
  change a+α*f.a*b+α*f.b*c+β*d ≤ _
  linarith only [u.trans e,v]

end Shannon.Adm.Partition
