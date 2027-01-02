module

public import Shannon.Boxes

@[expose] public section

/-!
# Budgets for recursive substitutions

Index coordinates by a binary tree. After a letter the left subtree
is available for an auxiliary test and the right subtree is available
for the continuation. Every price uses only finite levels of the tree.
-/

namespace Shannon
noncomputable section
open MeasureTheory Alphabet Set

namespace Box

variable {X Y : Type} {A B C D : Box}

/-- The observations of q include those of p and a free product factor. -/
def Enlarges (p : X → A) (q : X → B) : Prop :=
  ∃ (U : Box) (f : B → A × U), Rearrange B (A ⊠ᵇ U) f ∧
    (∀ x, (f (q x)).1 = p x) ∧ ∀ [Policy] (V : Prices), V.val B.A = V.val A.A * V.val U.A

variable {p : X → A} {q : X → B} {r : X → C} {s : X → D}

lemma Enlarges.pre {f : Y → X} (h : Enlarges p q) : Enlarges (p ∘ f) (q ∘ f) := by
  obtain ⟨U,g,hg,he,hv⟩ := h
  exact ⟨U,g,hg,fun _ => he _,hv⟩

lemma Enlarges.pair (h : Enlarges p q) (k : Enlarges r s) :
    Enlarges (A := A ⊠ᵇ C) (B := B ⊠ᵇ D) (fun x => (p x,r x)) (fun x => (q x,s x)) := by
  obtain ⟨U,f,hf,he,hv⟩ := h
  obtain ⟨W,g,hg,hd,hw⟩ := k
  have hh : Rearrange ((A ⊠ᵇ U) ⊠ᵇ (C ⊠ᵇ W)) ((A ⊠ᵇ C) ⊠ᵇ U ⊠ᵇ W)
      (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2))) := by
    have ht := (Rearrange.assoc C U W).comp (((Rearrange.swap U C).prod
      (Rearrange.id W)).comp (Rearrange.left U C W))
    exact (Rearrange.left A C (U ⊠ᵇ W)).comp (((Rearrange.id A).prod ht).comp
      (Rearrange.assoc A U (C ⊠ᵇ W)))
  refine ⟨U ⊠ᵇ W,_,hh.comp (hf.prod hg),fun _ => Prod.ext (he _) (hd _),?_⟩
  intro regime V
  simp only [V.prod,hv,hw]
  ring

lemma Enlarges.fixed (h : Enlarges p q) (g : X → C) :
    Enlarges (A := C ⊠ᵇ A) (B := C ⊠ᵇ B) (fun x => (g x,p x)) (fun x => (g x,q x)) := by
  obtain ⟨U,f,hf,he,hv⟩ := h
  refine ⟨U,_,(Rearrange.left C A U).comp ((Rearrange.id C).prod hf),
    fun _ => Prod.ext rfl (he _),?_⟩
  intro regime V
  simp only [V.prod,hv,mul_assoc]

end Box

structure Budget (X : Type) [AddCommGroup X] [TopologicalSpace X] where
  block : ℕ → Box
  proj : (n : ℕ) → X →+ block n
  cont : ∀ n, Continuous (proj n)
  onto : ∀ n, Function.Surjective (proj n)
  grows : ∀ n, Box.Enlarges (A := block n) (B := block (n+1)) (proj n) (proj (n+1))

namespace Budget
variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [AddCommGroup Y] [TopologicalSpace Y]

abbrev pair (T : Budget X) (U : Budget Y) : Budget (X × Y) where
  block n := T.block n ⊠ᵇ U.block n
  proj n := (T.proj n).prodMap (U.proj n)
  cont n := (T.cont n).prodMap (U.cont n)
  onto n := (T.onto n).prodMap (U.onto n)
  grows n := ((T.grows n).pre (f := Prod.fst)).pair ((U.grows n).pre (f := Prod.snd))

abbrev add (C : Box) (T : Budget X) : Budget (C × X) where
  block n := C ⊠ᵇ T.block n
  proj n := (AddMonoidHom.id C.A.Space).prodMap (T.proj n)
  cont n := continuous_id.prodMap (T.cont n)
  onto n := Function.surjective_id.prodMap (T.onto n)
  grows n := ((T.grows n).pre (f := Prod.snd)).fixed (C := C) Prod.fst

end Budget

abbrev Tree := List Bool → UnitAddCircle

namespace Tree
open Box

def branch (i : Bool) : Tree →+ Tree := AddMonoidHom.mk' (fun x j => x (i::j)) (fun _ _ => rfl)

def head : Tree →+ UnitAddCircle := AddMonoidHom.mk' (fun x => x []) (fun _ _ => rfl)

def put (r : UnitAddCircle) (u v : Tree) : Tree
  | [] => r
  | false :: j => u j
  | true :: j => v j

@[simp] lemma head_put (r u v) : head (put r u v) = r := rfl
@[simp] lemma left_put (r u v) : branch false (put r u v) = u := rfl
@[simp] lemma right_put (r u v) : branch true (put r u v) = v := rfl

@[simp] lemma put_head (x : Tree) : put (head x) (branch false x) (branch true x) = x := by
  funext l
  match l with
  | [] | false :: _ | true :: _ => rfl

@[fun_prop] lemma head_cont : Continuous head := continuous_apply _
@[fun_prop] lemma branch_cont (i) : Continuous (branch i) :=
  continuous_pi fun j => continuous_apply (i::j)

def level : ℕ → Box
  | 0 => letter
  | n+1 => letter ⊠ᵇ level n ⊠ᵇ level n

def take : (n : ℕ) → Tree →+ (level n).A.Space
  | 0 => head
  | n+1 => head.prod (((take n).comp (branch false)).prod ((take n).comp (branch true)))

lemma take_cont (n : ℕ) : Continuous (take n) := by
  induction n with
  | zero => exact head_cont
  | succ n ih =>
    exact head_cont.prodMk ((ih.comp (branch_cont false)).prodMk (ih.comp (branch_cont true)))

lemma take_onto (n : ℕ) : Function.Surjective (take n) := by
  induction n with
  | zero => exact fun r => ⟨put r 0 0,rfl⟩
  | succ n ih =>
    rintro ⟨r,u,v⟩
    obtain ⟨x,rfl⟩ := ih u
    obtain ⟨y,rfl⟩ := ih v
    exact ⟨put r x y,rfl⟩

lemma enlarge (n : ℕ) : Enlarges (A := level n) (B := level (n+1)) (take n) (take (n+1)) := by
  induction n with
  | zero => exact ⟨letter ⊠ᵇ letter,id,Rearrange.id _,fun _ => rfl,fun V => V.prod _ _⟩
  | succ n ih =>
    exact ((ih.pre (f := branch false)).pair (ih.pre (f := branch true))).fixed (C := letter) head

abbrev budget : Budget Tree := ⟨level,take,take_cont,take_onto,enlarge⟩

end Tree
end
end Shannon
