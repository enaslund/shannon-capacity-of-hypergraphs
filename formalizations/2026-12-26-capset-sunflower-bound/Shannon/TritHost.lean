module

public import Shannon.Paired
public import Shannon.AdmTiles

@[expose] public section

/-!
# A ternary position in a signed schedule

Store the extra trit with the base letter. The schedule sees it at
position zero, with trits 0 and 1 representing the doubled digit and
trit 2 representing the singleton. The two doubled lifts are independent.
Keeping all three lifts separate also allows a ternary quotient.
-/

noncomputable section
namespace Shannon.Schedule.Trit
open Tensor (Global)
open Target (cap exact_cap K ternary)
open Region Orders Base
open scoped NNReal

variable {α : Type} {v : ℕ → ℝ} {B : Base α} {V : Global cap}
  {J : Finset ℕ} {e : Option ℕ} {i : Fin 3} {a b : ℝ}

def product (B : Base α) : Base (α × Fin 3) where
  M := ⟨fun x y z => B.M.H x.1 y.1 z.1 ∧ C3 x.2 y.2 z.2,
    fun _ => ⟨B.M.diag _, C3_diag _⟩⟩
  w x := B.w x.1
  role x := B.role x.1
  project _ _ _ h := B.project _ _ _ h.1

lemma product_price [Fintype α] [Nonempty α] (V : Global cap) (hw : ∀ i, 0 < B.w i) :
    (product B).M.price V (product B).w ≤ B.M.price V B.w * capacity C3 := by
  have h : ∃ i, 0 < B.w i := ⟨Classical.arbitrary α, hw _⟩
  have g : ∃ i, 0 < (product B).w i := ⟨(Classical.arbitrary α, 2), hw _⟩
  rw [(product B).M.eq V g, B.M.eq V h, ← exact_cap V,
    ← V.multiply _ _ (Signed.product (B.M.graph B.w h) cap) rfl]
  apply V.transport
  refine ⟨fun x => x, fun _ _ _ h => h, ?_⟩
  rintro ⟨x,t⟩
  change (B.w x).toNNReal * (![1,1,1] t : ℝ).toNNReal = (B.w x).toNNReal
  fin_cases t <;> simp

abbrev Word (α : Type) := Raw (α × Fin 3)

def digit₀ (t : Fin 3) : Fin 2 := if t = 2 then 1 else 0

def view (x : Word α) : Raw α :=
  (x.1.1, if x.1.2 = 2 then x.2.erase 0 else insert 0 x.2)

lemma digit_view (x : Word α) : digit 0 (B.cell (view x)) = digit₀ x.1.2 := by
  unfold view digit₀
  split <;> simp [digit,cell]

lemma project {x y z : Word α} (h : ((product B).host v).H x y z) :
    (B.host v).H (view x) (view y) (view z) := by
  refine ⟨h.1.1, fun j => ?_⟩
  by_cases hj : j = 0
  · subst j
    rw [digit_view, digit_view, digit_view]
    have ht : ∀ l m n, C3 l m n → S2 (digit₀ l) (digit₀ m) (digit₀ n) := by
      unfold C3 S2
      decide
    exact ht _ _ _ h.1.2
  have eq (x : Word α) :
      digit j (B.cell (view x)) = digit j ((product B).cell x) := by
    unfold view
    split <;> by_cases h : j ∈ x.2 <;> simp [digit,cell,hj,h]
  rw [eq,eq,eq]
  exact h.2 j

def tag (t : Fin 3) (x : Raw α) : Word α := ((x.1,t),x.2)

lemma on_single {x : Raw α} (h₀ : 0 ∉ J) (hx : inSet J x) :
    view (tag 2 x) = x := by
  have h : 0 ∉ x.2 := fun m => h₀ (hx m)
  simp [view,tag,h]

lemma on_double (x : Raw α) {t : Fin 3} (ht : t ≠ 2) :
    view (tag t x) = setZero 0 x := by
  simp [view,tag,ht,setZero]

lemma stamp {p : Word α → Prop} (t : Fin 3) (A : B.Arm v V J e i a)
    (mem : ∀ x, B.atLabel J e i x → p (tag t x)) :
    Has V ((product B).host v) p a := by
  apply Has.embed A (tag t) mem
  · exact fun _ _ _ _ _ _ h => ⟨h.1.1,h.2⟩
  · exact fun _ _ => rfl

lemma twice {p : Word α → Prop} (A : B.Arm v V J e i a)
    (mem : ∀ x, B.atLabel J e i x → ∀ t, t ≠ 2 → p (tag t x)) :
    Has V ((product B).host v) p (2*a) := by
  let q (t : Fin 3) (x : Word α) := p x ∧ x.1.2 = t
  have H (t : Fin 3) (ht : t ≠ 2) : Has V ((product B).host v) (q t) a :=
    stamp t A (fun x hx => ⟨mem x hx t ht,rfl⟩)
  rw [two_mul]
  apply pair (s := false) (H 0 (by decide)) (H 1 (by decide))
    (fun _ h => h.1) (fun _ h => h.1)
  have key (j : Fin 2) (x : Word α) (h : ![q 0,q 1] j x) : x.1.2 = j.castSucc := by
    fin_cases j <;> exact h.2
  have test : ∀ l m n : Fin 2, C3 l.castSucc m.castSucc n.castSucc → l = m ∧ m = n := by
    unfold C3
    decide
  intro l m n x y z hx hy hz h
  apply test
  rw [← key _ _ hx, ← key _ _ hy, ← key _ _ hz]
  exact h.1.2

lemma enters {x : Raw α} {j : ℕ} (hj : j ∉ J) (hx : B.atLabel J none i x) :
    B.along e j (setZero j x) =
      if i = 0 then (if e = some j then 2 else 1, 1) else (advance i, 0) := by
  have h : ordinary (B.cell x) = i := hx.2
  have hn : state e (B.cell x) = 0 ↔ i = 0 := by
    rw [← h, ← initial_state e (B.cell x)]
    exact (by decide : ∀ s, s = 0 ↔ initial s = 0) _
  have hd : digit j (B.cell (setZero j x)) = 0 := by simp [digit,cell,setZero]
  unfold along path
  rw [erase_zero hj hx.1]
  simp [hd,step,hn,initial_state,h]

lemma stays {x : Raw α} {j : ℕ} (hj : j ∉ J) (hx : B.atLabel J e i x) :
    B.along e j x = (i,2) := by
  have hn : j ∉ x.2 := fun m => hj (hx.1 m)
  have hd : digit j (B.cell x) = 1 := by simp [digit,cell,hn]
  have hr : drop j (B.cell x) = B.cell x := by simp [drop,cell,hn]
  simp [along,path,step,hd,hr,changed_state,hx.2]

def Arm (B : Base α) (v : ℕ → ℝ) (V : Global cap)
    (J : Finset ℕ) (e : Option ℕ) (i : Fin 3) (a : ℝ) :=
  Has V ((product B).host v)
    (fun x => inSet J x ∧ label e (B.cell (view x)) = i) a

/-- Place the two copies of the first arm and one copy of the second
at their separate trits. This step keeps their exact ternary price. -/
lemma ternary_step (h₀ : 0 ∉ J) (A : B.Arm v V J none 1 a) (C : B.Arm v V J none 2 b) :
    Arm B v V J none 2 (K V a a b) := by
  let p (x : Word α) := inSet J x ∧ label none (B.cell (view x)) = 2
  let q (t : Fin 3) (x : Word α) := p x ∧ x.1.2 = t
  have H (t : Fin 3) (ht : t ≠ 2) : Has V ((product B).host v) (q t) a := by
    apply stamp t A
    intro x hx
    refine ⟨⟨hx.1,?_⟩,rfl⟩
    rw [on_double _ ht, ← path_label none 0]
    exact congrArg Prod.fst (enters (e := none) h₀ hx)
  have L : Has V ((product B).host v) (q 2) b := by
    apply stamp 2 C
    intro x hx
    exact ⟨⟨hx.1,by rw [on_single h₀ hx.1]; exact hx.2⟩,rfl⟩
  have pos : 0 < K V a a b := A.pos.trans_le (ternary.lower V ![a,a,b] 0)
  change Has V _ p _
  apply Or.resolve_left (_ : Can V _ p (K V a a b)) pos.ne'
  apply Can.gate (P := q) ternary
  · intro t
    apply Or.inr
    fin_cases t
    · exact H 0 (by decide)
    · exact H 1 (by decide)
    · exact L
  · exact fun _ _ h => h.1
  · intro l m n x y z hx hy hz h
    rw [← hx.2, ← hy.2, ← hz.2]
    exact h.1.2

end Shannon.Schedule.Trit
