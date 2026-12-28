module

public import Shannon.FlowerGates

@[expose] public section

/-!
# Products with unrestricted coordinates

A box specifies one digit or a wildcard at each coordinate of a
product. The wildcard retains a whole contact, at price one. Since
boxes can overlap, a product word carries the name of the particular
box in which it is being used. Every reading on such named words
must project to a permitted reading of names.
-/

namespace Shannon.Flower.Wide
open Tensor Region Adm.Partition

namespace Boxes

def wild (d : ℕ) : Bool := 4 ≤ d%8
def digit (g : Kind) (d : ℕ) : g.Index := Fin.ofNat g.size (d%8)

instance decidableReading (g : Kind) :
    ∀ x y z, Decidable (g.model.H x y z) := by
  cases g
  · change ∀ i j k : Fin 2, Decidable (S2 i j k)
    unfold S2
    infer_instance
  · change ∀ i j k : Fin 3, Decidable (Ak 2 i j k)
    infer_instance
  · change ∀ i j k : Fin 4, Decidable (Adm.evenRel i j k)
    infer_instance
  · change ∀ i j k : Fin 4, Decidable (Seeds.H i j k)
    unfold Seeds.H
    infer_instance
  · change ∀ i j k : Fin 3, Decidable (segment.H i j k)
    unfold segment Seeds.segment
    infer_instance

def reads (g : Kind) (x y z : g.Index) : Bool := decide (g.model.H x y z)

lemma reads_of {g : Kind} {x y z : g.Index} (h : g.model.H x y z) :
    reads g x y z = true := decide_eq_true h

/-- Permissive at a wildcard. Any actual product reading passes. -/
def possible : List Kind → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | g::l, i, j, k =>
    (wild i || wild j || wild k || reads g (digit g i) (digit g j) (digit g k)) &&
      possible l (i/8) (j/8) (k/8)

def reading (l : List Kind) : Weak ℕ := fun i j k => possible l i j k

instance (l : List Kind) (i j k : ℕ) : Decidable (reading l i j k) := by
  unfold reading
  infer_instance

def pick (g : Kind) (c d : ℕ) := g.order (side c) (digit g d)

def cell (b : Book) : List Kind → ℕ → ℕ → Quote
  | [], _, _ => 1
  | g::l, c, d =>
    (if wild d then 1 else b.atPoint (c%1024/2) g (pick g c d)) * cell b l (c/1024) (d/8)

noncomputable section
variable {b : Book} (M : Panel b)

def weight (M : Panel b) (g : Kind) (c : ℕ) :=
  M.x (c%1024/2) g ∘ g.order (side c)

def value : List Kind → ℕ → ℕ → ℝ
  | [], _, _ => 1
  | g::l, c, d =>
    (if wild d then 1 else weight M g c (digit g d)) * value l (c/1024) (d/8)

lemma prices (l : List Kind) (c d : ℕ) : M.L (cell b l c d) (value M l c d) := by
  induction l generalizing c d with
  | nil => exact M.one
  | cons g l ih =>
    rw [cell,value]
    refine M.mul ?_ (ih _ _)
    split
    · exact M.one
    · exact M.point _ _ _

def fits (g : Kind) (d : ℕ) (x : g.Index) : Prop := wild d ∨ x = digit g d

private lemma first {g : Kind} {d e f : ℕ} {x y z : g.Index}
    (hd : fits g d x) (he : fits g e y) (hf : fits g f z) (h : g.model.H x y z) :
    (wild d || wild e || wild f || reads g (digit g d) (digit g e) (digit g f)) = true := by
  simp only [Bool.or_eq_true]
  rcases hd with u | rfl
  · exact .inl (.inl (.inl u))
  rcases he with u | rfl
  · exact .inl (.inl (.inr u))
  rcases hf with u | rfl
  · exact .inl (.inr u)
  exact .inr (reads_of h)

private def Realized {T : Graph} (V : Global T) (l : List Kind) (v : ℕ → ℝ) : Prop :=
  ∃ (α : Type) (D : Host α) (p : ℕ → α → Prop),
    Costs V D 1 ∧ (∀ i, Can V D (p i) (v i)) ∧
    ∀ {i j k x y z}, p i x → p j y → p k z → D.H x y z → reading l i j k

private lemma realizes (l : List Kind) (c : ℕ) :
    Realized M.V l (value M l c) := by
  induction l generalizing c with
  | nil =>
    refine ⟨Unit,⟨fun _ _ _ => True,fun _ => 1⟩,fun _ _ => True,?_,?_,?_⟩
    · exact ⟨Binary.atom 1 zero_lt_one,(Binary.atom_price M.V _ _).le,fun _ => (),
        fun _ _ _ _ => trivial,fun _ => by simp [Binary.atom,Weighted.atom]⟩
    · exact fun _ => Can.point (x := ()) trivial zero_le_one rfl
    · exact fun _ _ _ _ => rfl
  | cons g l ih =>
    obtain ⟨α,D,p,hd,hp,pr⟩ := ih (c/1024)
    have hw : Nonneg (weight M g c) := fun _ => (M.xp _ _ _).le
    have unit : g.model.price M.V (weight M g c) = 1 :=
      (Kind.contact_order (M.law _ _) (side c)).unit
    obtain ⟨hc,ha⟩ := whole g.model M.V hw unit
    refine ⟨g.Index × α,cross (ground g.model (weight M g c)) D,
      fun i x => fits g i x.1 ∧ p (i/8) x.2,by simpa only [one_mul] using hc.cross hd,?_,?_⟩
    · intro i
      rw [value]
      refine cross_can (p := fits g i) ?_ (hp (i/8)) (fun _ _ h e => ⟨h,e⟩)
      split
      next e => exact ha.weaken fun _ _ => Or.inl e
      · exact Can.point (x := digit g i) (.inr rfl) (hw _) rfl
    · intro i j k x y z a d e h
      exact Bool.and_eq_true_iff.mpr ⟨first a.1 d.1 e.1 h.1,pr a.2 d.2 e.2 h.2⟩

private def copies {α : Type} (D : Host α) (p : ℕ → α → Prop) :
    Host {x : ℕ × α // p x.1 x.2} :=
  ⟨fun x y z => D.H x.val.2 y.val.2 z.val.2,fun x => D.w x.val.2⟩

theorem bound (l : List Kind) (c : ℕ) (t : Tree)
    (ok : t.check (fun i => [i]) (reading l) = true) :
    t.run (exactPrices M.V) (value M l c) ≤ 1 := by
  obtain ⟨α,D,p,hd,hp,pr⟩ := realizes M l c
  let name := fun x : {x : ℕ × α // p x.1 x.2} => x.val.1
  have h : Projects (copies D p) (reading l) name :=
    fun x y z e => pr x.property y.property z.property e
  have k (i) : Covers M.V (copies D p) name [i] (value M l c i) := by
    rcases hp i with e|⟨a,X,hX,⟨f⟩⟩
    · exact Or.inl e
    · exact Or.inr ⟨a,X,hX,⟨fun j => ⟨(i,f.f j),f.member j⟩,
        fun _ => List.mem_singleton_self _,f.lift,f.wt⟩⟩
  have d := hd.map (E := copies D p) (fun x => x.val.2) (fun _ _ _ => id) (fun _ => rfl)
  exact d.bound (t.sound _ _ (exact_honest _) h k ok)

end
end Boxes
end Shannon.Flower.Wide
