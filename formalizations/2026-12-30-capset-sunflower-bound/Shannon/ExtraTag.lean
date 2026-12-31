module

public import Shannon.CrownPower
public import Shannon.TritContact
public import Shannon.RegionTensor
public import Shannon.RegionNode

@[expose] public section

/-!
# Restoring an ordinary tip

Append one unit ordered position. Its doubled side puts the
incident centers into the one-tip graph while its singleton
side adds them to the marked vertices.
-/

noncomputable section
namespace Shannon.Axial.Extra
open Tensor Target Region
open scoped NNReal

variable {V : Global cap} {α ι : Type} [Fintype ι] {D : Host α}

private def permits (u : Option ι) (x : ι) : Prop := ∀ i, u = some i → x = i

private def select (a : ι → ℝ) (i : Option ι) :=
  match i with
  | none => (1:ℝ)
  | some j => a j

private lemma tag (M : Model ι) {a : ι → ℝ} (h : ∀ i, 0 < a i) (hw : ∃ i, 0 < a i)
    (e : M.price V a = 1) (i : Option ι) :
    Has V (factor (M.graph a hw)) (permits i) (select a i) := by
  cases i with
  | none =>
    rw [M.eq V hw] at e
    exact ⟨zero_lt_one,_,e.ge,⟨id,fun _ _ h => by contradiction,fun _ _ _ h => h,fun _ => rfl⟩⟩
  | some i =>
    exact point (x := i) (fun _ he => Option.some.inj he) (h i) (Real.coe_toNNReal _ (h i).le)

/-- The first four labels are the other ordinary sites, the two endpoint
classes and the extra tip. The last three are the marked sites, the
incident centers and all other centers. -/
def admissible (i j k : Fin 7) : Bool :=
  (i == j && j == k) ||
  (i ≤ 4 && j ≤ 4 && k ≤ 4 &&
    (([i,j,k].count 4 == 1) || (1 ∈ [i,j,k] && 2 ∈ [i,j,k] && 3 ∈ [i,j,k]))) ||
  ([i,j,k].count 5 == 2 && 3 ∈ [i,j,k])

private abbrev Label := Fin 8
private def base : Label → Fin 7 := ![0,1,2,3,4,5,5,6]
private def bit : Label → Option (Fin 2) := ![none,none,none,some 0,none,some 0,some 1,none]

private def reads (i j k : Label) : Bool :=
  admissible (base i) (base j) (base k) &&
  match bit i, bit j, bit k with
  | some x, some y, some z => x.val + y.val + z.val != 2
  | _, _, _ => true

variable (s : Contact V)
private def leftTag := ordered.graph ![s.x,s.y] ⟨0,s.xp⟩

private def tagged (P : Fin 7 → α → Prop)
    (test : ∀ i j k x y z, P i x → P j y → P k z → D.H x y z → admissible i j k) :
    Pattern (prod D (factor (leftTag s))) Label where
  part i x := P (base i) x.1 ∧ permits (bit i) x.2
  reads := reads
  test := by
    intro i j k x y z h g f r
    unfold reads
    simp only [test _ _ _ _ _ _ h.1 g.1 f.1 r.1,true_and,Bool.and_eq_true]
    split
    next a b c ha hb hc =>
      rw [← h.2 _ ha,← g.2 _ hb,← f.2 _ hc]
      exact bne_iff_ne.mpr r.2
    · rfl

def value (r a b m z w : ℝ) :=
  S V (r + Layer.Crown.Q V a b (z*s.x) (4*s.x)) (m + z*s.y) + w

private def labels : Fin 4 → Label := ![1,2,5,3]

private theorem legal : ∀ i j k, reads (labels i) (labels j) (labels k) →
    Layer.Crown.test i j k := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem restored (G : Graph) (P : Fin 7 → G.val.Letter → Prop)
    (test : ∀ i j k x y z, P i x → P j y → P k z → G.val.H x y z → admissible i j k)
    {p : G.val.Letter → Prop} (sub : ∀ i x, P i x → p x)
    {r a b m z w : ℝ} (A : ∀ i, Has V (host G) (P i) (![r,a,b,4,m,z,w] i)) :
    Has V (host G) p (value s r a b m z w) := by
  let F := tagged (D := host G) s P test
  have hf : F.reads = reads := rfl
  have each (i : Label) : F.Priced V [i]
      (![r,a,b,4,m,z,w] (base i) * select ![s.x,s.y] (bit i)) := by
    have l := tag ordered (a := ![s.x,s.y])
      (by intro j; fin_cases j; exact s.xp; exact s.yp) ⟨0,s.xp⟩ s.unit (bit i)
    exact F.leaf i ((A (base i)).product l)
  have u := each 0
  have d := each 4
  have f := each 7
  simp [base,bit,select] at u d f
  have k : F.Priced V [1,2,5,3] (Layer.Crown.Q V a b (z*s.x) (4*s.x)) := by
    refine combine (prod (host G) (factor (leftTag s))) (fun x => ⟨G.val.diag _,(leftTag s).val.diag _⟩) Layer.Crown.tip
      (P := fun i => F.part (labels i)) (w := ![a,b,z*s.x,4*s.x]) ?_ ?_ ?_
    · intro i
      have e := each (labels i)
      fin_cases i <;> simpa [labels,Pattern.Priced,base,bit,select] using e
    · intro i x hx
      exact ⟨labels i,(show ∀ i, labels i ∈ [1,2,5,3] by decide) _,hx⟩
    · intro i j k x y z hx hy hz e
      exact legal _ _ _ (F.test hx hy hz e)
  have y := u.join k false (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have m' := d.join (each 6) false (by unfold Pattern.fits; rw [hf]; decide)
  have l := y.join m' true (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have q := l.join f false (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have h := Has.cancel (p := p) (leftTag s) q
    (by rintro x ⟨j,_,hx⟩; exact sub _ _ hx.1) G.val.diag (fun _ _ => NNReal.coe_nonneg _)
  have he : V.val (leftTag s) = 1 := (ordered.eq V ⟨0,s.xp⟩).symm.trans s.unit
  rw [he,div_one] at h
  exact h

end Shannon.Axial.Extra
