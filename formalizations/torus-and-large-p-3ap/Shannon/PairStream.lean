module

public import Shannon.Offers

@[expose] public section

/-!
# Reading a common first coordinate of two sets
-/

namespace Shannon.Tree
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Budget intervalIntegral

abbrev Tagged := UnitAddCircle × UnitAddCircle × Fork

def merge (x : Tagged) := (x.2.1,join (x.1,x.2.2))
def tag (E F : Set Tree) :=
  merge ⁻¹' twins 0 (1/2) (interior E) (interior F)

lemma tag_open (E F) : IsOpen (tag E F) :=
  (twins_open isOpen_interior isOpen_interior _ _).preimage
    (show Continuous merge by unfold merge; fun_prop)

lemma tag_inside {E F} {x y z : Tagged} (h : inside (tag E F) x y z) :
    inside (E ∪ F) (merge x).2 (merge y).2 (merge z).2 := by
  have hh (x) (hx : x ∈ tag E F) : (merge x).2 ∈ E ∪ F :=
    Or.imp (fun a => interior_subset a.2) (fun a => interior_subset a.2)
      (show merge x ∈ twins 0 (1/2) (interior E) (interior F) from hx)
  refine ⟨hh _ h.1,hh _ h.2.1,hh _ h.2.2.1,?_⟩
  change join (x.1,x.2.2) + join (z.1,z.2.2) = join (y.1,y.2.2) + join (y.1,y.2.2)
  rw [←join_add,←join_add]
  exact congrArg (fun a : Tagged => join (a.1,a.2.2)) h.2.2.2

variable [regime : Policy] (V : Prices)

lemma tag_gain (E F : Set Tree) :
    pair.withLetter.withLetter.gain V (tag E F) ≤
      budget.withLetter.gain V (twins 0 (1/2) (interior E) (interior F)) := by
  let f (x : UnitAddCircle × Tree) := (head x.2,x.1,branch false x.2,branch true x.2)
  have hh : f ⁻¹' tag E F = twins 0 (1/2) (interior E) (interior F) := by
    ext x
    change (x.1,join (unpack x.2)) ∈ twins 0 (1/2) (interior E) (interior F) ↔ _
    rw [join_unpack,Prod.mk.eta]
  conv_rhs => rw [← hh]
  exact Budget.unroll budget.withLetter pair.withLetter.withLetter V (f := f) (by unfold f; fun_prop) (tendsto_add_atTop_nat 1)
    (fun _ x => (x.2.1,x.1,x.2.2)) (fun _ => Box.Rearrange.peel _ _ _)
    (fun _ _ => rfl) (by intro; rfl) (tag_open E F)

def common (E F : Set Tree) : Stream where
  cost r := pair.paired V (atLetter E r) (atLetter F r)
  pos _ := pair.paired_nonneg V (atLetter_open _ _) (atLetter_open _ _)
  int a b := by
    unfold paired
    by_cases h : regime.split
    · simp only [ite_eq_left h]
      exact ((single V E).int a b).add ((single V F).int a b)
    simp only [ite_eq_right h]
    exact (pair.withLetter.density_int V (tag_open E F) _ _).const_mul _

lemma common_price {E F : Set Tree} {l u : ℝ} (hl : l ≤ u) (hu : u ≤ l+2)
    (g : UnitAddCircle → ℝ) (hg : Measurable g)
    (hc : ∀ x y z, inside (E ∪ F) x y z → 2*g (head y) ≤ g (head x)+g (head z) ∧
      (g (head x)=g (head y) → head x=head y)) :
    (common V E F).pay l u ≤ 2*V.val full*budget.paired V (interior E) (interior F) := by
  by_cases h : regime.split
  · simp only [Stream.pay,common,paired,ite_eq_left h]
    change (∫ t in l..u, (single V E) t + (single V F) t) ≤ _
    rw [integral_add ((single V E).int _ _) ((single V F).int _ _),mul_add]
    exact add_le_add (single_price V hl hu g hg (fun x y z k => hc _ _ _
      ⟨.inl k.1,.inl k.2.1,.inl k.2.2.1,k.2.2.2⟩)) (single_price V hl hu g hg
      (fun x y z k => hc _ _ _ ⟨.inr k.1,.inr k.2.1,.inr k.2.2.1,k.2.2.2⟩))
  simp only [Stream.pay,common,paired,ite_eq_right h,both]
  rw [intervalIntegral.integral_const_mul,mul_left_comm]
  have hp : 0 < V.val full := Box.letter.pos V
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 4*V.val full by positivity)
  exact (pair.withLetter.read_band V (tag_open E F) g hg
    (fun x y z k => hc _ _ _ (tag_inside k)) hl hu).trans
      (mul_le_mul_of_nonneg_left (tag_gain V E F) (by positivity))

end
end Shannon.Tree
