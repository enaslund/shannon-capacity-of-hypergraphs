module

public import Shannon.AxialRank
public import Shannon.TritContact
public import Shannon.RegionTensor
public import Shannon.RegionNode

@[expose] public section

/-!
# Restoring an ordinary tip

An ordinary ternary comparison uses two endpoint classes and a tip.
If two copies of a new center can meet that tip, we cannot add the
center independently. Attach a unit ordered pair and a unit ternary
line. Two copies of the center now augment the two endpoint classes.
The third copy forms an ordered pair with the tip.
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

private lemma pairTag (G H : Graph) {p : G.val.Letter → Prop} {q : H.val.Letter → Prop}
    {a b : ℝ} (ha : Has V (factor G) p a) (hb : Has V (factor H) q b) :
    Has V (factor (Signed.product G H)) (fun x => p x.1 ∧ q x.2) (a*b) := by
  refine (ha.product hb).embed id (fun _ h => h) (fun _ _ _ _ _ _ h => h) ?_
  exact fun _ _ => NNReal.coe_mul _ _

/-- The first four labels are the other ordinary sites, the two endpoint
classes and the extra tip. The last three are the marked sites, the
incident centers and all other centers. -/
def admissible (i j k : Fin 7) : Bool :=
  (i == j && j == k) ||
  (i ≤ 4 && j ≤ 4 && k ≤ 4 &&
    (([i,j,k].count 4 == 1) || (1 ∈ [i,j,k] && 2 ∈ [i,j,k] && 3 ∈ [i,j,k]))) ||
  ([i,j,k].count 5 == 2 && 3 ∈ [i,j,k])

private abbrev Label := Fin 10
private def base : Label → Fin 7 := ![0,1,2,3,4,5,5,5,5,6]
private def bit : Label → Option (Fin 2) :=
  ![none,none,none,some 0,none,some 0,some 0,some 0,some 1,none]
private def digit : Label → Option (Fin 3) :=
  ![none,none,none,some 2,none,some 0,some 1,some 2,none,none]

private def reads (i j k : Label) : Bool :=
  admissible (base i) (base j) (base k) &&
  (match bit i, bit j, bit k with
   | some x, some y, some z => x.val+y.val+z.val != 2
   | _, _, _ => true) &&
  (match digit i, digit j, digit k with
   | some x, some y, some z => x+y+z == 0
   | _, _, _ => true)

private lemma legal (i j k : Label) (x y z : Fin 2 × Fin 3)
    (a : permits (bit i) x.1 ∧ permits (digit i) x.2)
    (b : permits (bit j) y.1 ∧ permits (digit j) y.2)
    (c : permits (bit k) z.1 ∧ permits (digit k) z.2)
    (e : admissible (base i) (base j) (base k))
    (h : S2 x.1 y.1 z.1 ∧ C3 x.2 y.2 z.2) : reads i j k := by
  unfold reads
  simp only [e,true_and,Bool.and_eq_true]
  constructor
  · split
    next x' y' z' hx hy hz =>
      rw [← a.1 _ hx, ← b.1 _ hy, ← c.1 _ hz]
      exact bne_iff_ne.mpr h.1
    · rfl
  · split
    next x' y' z' hx hy hz =>
      rw [← a.2 _ hx, ← b.2 _ hy, ← c.2 _ hz]
      exact beq_iff_eq.mpr h.2
    · rfl

variable (s : Contact V) (t : TritContact V)
private def leftTag := ordered.graph ![s.x,s.y] ⟨0,s.xp⟩
private def rightTag := ternary.graph ![t.a,t.a,t.b] ⟨0,t.ap⟩
private def tags := Signed.product (leftTag s) (rightTag t)

private def tagged (P : Fin 7 → α → Prop)
    (test : ∀ i j k x y z, P i x → P j y → P k z → D.H x y z → admissible i j k) :
    Pattern (prod D (factor (tags s t))) Label where
  part i x := P (base i) x.1 ∧ (permits (bit i) x.2.1 ∧ permits (digit i) x.2.2)
  reads := reads
  test := by
    intro i j k x y z h g f r
    exact legal i j k x.2 y.2 z.2 h.2 g.2 f.2 (test _ _ _ _ _ _ h.1 g.1 f.1 r.1) r.2

private def cell : Fin 3 → List Label := ![[1,5],[2,6],[7,3]]
private def inside : List Label := [1,5,2,6,7,3]

private theorem colors : ∀ i j k, ∀ a ∈ cell i, ∀ b ∈ cell j, ∀ c ∈ cell k,
    reads a b c → C3 i j k := by unfold C3; decide +kernel

private lemma tri {F : Pattern D Label} (h : F.reads = reads) (hd : ∀ x, D.H x x x)
    {a b c : ℝ} (A : F.Priced V [1,5] a) (B : F.Priced V [2,6] b) (C : F.Priced V [7,3] c) :
    F.Priced V inside (K V ((a+b)/2) ((a+b)/2) c) := by
  have H : F.Priced V inside (K V a b c) := by
    refine combine D hd ternary (P := fun i x => ∃ j ∈ cell i, F.part j x) ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact A
      · exact B
      · exact C
    · rintro i x ⟨j,hj,hx⟩
      exact ⟨j,(show ∀ i, ∀ j ∈ cell i, j ∈ inside by decide) _ _ hj,hx⟩
    · rintro i j k x y z ⟨a,ha,hx⟩ ⟨b,hb,hy⟩ ⟨c,hc,hz⟩ e
      exact colors _ _ _ _ ha _ hb _ hc (h ▸ F.test hx hy hz e)
  obtain ⟨_,X,hX,m⟩ := H
  have h' : 0 < (a+b)/2 := half_pos (add_pos (Has.pos A) (Has.pos B))
  refine ⟨h'.trans_le (ternary.lower V ![(a+b)/2,(a+b)/2,c] 0),X,?_,m⟩
  exact (balance V (Has.pos A).le (Has.pos B).le (Has.pos C)).trans hX

def value (r h m z w : ℝ) :=
  let a := h/2 + z*(s.x*t.a)
  let c := S V (z*(s.x*t.b)) (4*(s.x*t.b))
  S V (r + K V a a c) (m + z*s.y) + w

set_option maxHeartbeats 1600000 in
theorem restored (G : Graph) (P : Fin 7 → G.val.Letter → Prop)
    (test : ∀ i j k x y z, P i x → P j y → P k z → G.val.H x y z → admissible i j k)
    {p : G.val.Letter → Prop} (sub : ∀ i x, P i x → p x)
    {r a b m z w : ℝ} (A : ∀ i, Has V (host G) (P i) (![r,a,b,4,m,z,w] i)) :
    Has V (host G) p (value s t r (a+b) m z w) := by
  let F := tagged (D := host G) s t P test
  have hf : F.reads = reads := rfl
  have each (i : Label) : F.Priced V [i]
      (![r,a,b,4,m,z,w] (base i) *
        (select ![s.x,s.y] (bit i) * select ![t.a,t.a,t.b] (digit i))) := by
    have l := tag ordered (a := ![s.x,s.y])
      (by intro j; fin_cases j; exact s.xp; exact s.yp) ⟨0,s.xp⟩ s.unit (bit i)
    have d := tag ternary (a := ![t.a,t.a,t.b])
      (by intro j; fin_cases j; exact t.ap; exact t.ap; exact t.bp) ⟨0,t.ap⟩ t.unit (digit i)
    exact F.leaf i ((A (base i)).product (pairTag (leftTag s) (rightTag t) l d))
  have u := each 0
  have a₁ := each 1
  have a₂ := each 2
  have c := each 3
  have d := each 4
  have z₁ := each 5
  have z₂ := each 6
  have z₃ := each 7
  have z₄ := each 8
  have f := each 9
  simp [base,bit,digit,select] at u a₁ a₂ c d z₁ z₂ z₃ z₄ f
  have hd (x : G.val.Letter × (tags s t).val.Letter) :
      (prod (host G) (factor (tags s t))).H x x x :=
    ⟨G.val.diag _, (tags s t).val.diag _⟩
  have k := tri hf hd
    (a₁.join z₁ false (by unfold Pattern.fits; rw [hf]; decide))
    (a₂.join z₂ false (by unfold Pattern.fits; rw [hf]; decide))
    (z₃.join c true (by unfold Pattern.fits; rw [hf]; decide))
  have y := u.join k false (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have m' := d.join z₄ false (by unfold Pattern.fits; rw [hf]; decide)
  have l := y.join m' true (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have q := l.join f false (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have h := Has.cancel (p := p) (tags s t) q
    (by rintro x ⟨j,_,hx⟩; exact sub _ _ hx.1) G.val.diag (fun _ _ => NNReal.coe_nonneg _)
  have he : V.val (tags s t) = 1 := by
    rw [tags,V.multiply _ _ _ rfl,leftTag,rightTag,← ordered.eq V,← ternary.eq V]
    exact (congrArg₂ (· * ·) s.unit t.unit).trans (one_mul _)
  rw [he,div_one] at h
  have eq : (a + z * (s.x*t.a) + (b + z * (s.x*t.a)))/2 = (a+b)/2 + z*(s.x*t.a) := by ring
  unfold value
  rw [← eq]
  exact h

end Shannon.Axial.Extra
