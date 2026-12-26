module

public import Shannon.Region
public import Shannon.Orders

@[expose] public section

/-!
# Combining independently chosen orders on the same physical product

An arm is a lower bound on one specified subset. A zero in the new
position multiplies the weight by the ratio. A one preserves the weight.
The two subexpressions may be proved with different last positions.
-/

noncomputable section
namespace Shannon.Schedule

open Tensor (Graph Global Model)
open Orders Region

variable {T : Graph} {V : Global T} {α : Type} {D : Host α} {a b c : ℝ}

section Junction
variable {π : α → Path} {ok : α → Prop} {i : Fin 3}

def Part (ok : α → Prop) (π : α → Path) (i k : Fin 3) (x : α) :=
  ok x ∧ π x = (i,k)

def half (ok : α → Prop) (π : α → Path) (i : Fin 3) (k : Fin 2) (x : α) :=
  ok x ∧ (π x).1 = i ∧ side (π x).2 = k

def Reads (D : Host α) (π : α → Path) : Prop :=
  ∀ x y z, D.H x y z → projects (π x) (π y) (π z)

lemma independent_sum (h : Reads D π)
    (A : Has V D (Part ok π i 1) a) (B : Has V D (Part ok π i 2) b) :
    Has V D (half ok π i 1) (a+b) := by
  have hmem (j : Fin 2) (x : α) (hx : ![Part ok π i 1,Part ok π i 2] j x) :
      π x = (i,j.succ) := by
    fin_cases j <;> exact hx.2
  apply pair (s := false) A B
  · exact fun x hx => ⟨hx.1,by rw [hx.2]; exact ⟨rfl,rfl⟩⟩
  · exact fun x hx => ⟨hx.1,by rw [hx.2]; exact ⟨rfl,rfl⟩⟩
  intro l m n x y z hx hy hz he
  have pr := h x y z he
  rw [hmem _ _ hx,hmem _ _ hy,hmem _ _ hz] at pr
  have hi (j : Fin 2) : side j.succ = 1 := by unfold side; simp
  obtain ⟨e,f⟩ := (pr.2 rfl rfl).2 (hi _) (hi _) (hi _)
  exact ⟨Fin.succ_injective _ e,Fin.succ_injective _ f⟩

lemma join (h : Reads D π)
    (A : Has V D (Part ok π i 0) a) (B : Has V D (half ok π i 1) b) :
    Has V D (fun x => ok x ∧ (π x).1 = i) (Binary.S V a b) := by
  have hmem (j : Fin 2) (x : α) (hx : ![Part ok π i 0,half ok π i 1] j x) :
      (π x).1 = i ∧ side (π x).2 = j := by
    fin_cases j
    · have he : π x = (i,0) := hx.2
      rw [he]
      exact ⟨rfl,rfl⟩
    · exact hx.2
  apply pair (s := true) A B
  · exact fun x hx => ⟨hx.1,congrArg Prod.fst hx.2⟩
  · exact fun _ hx => ⟨hx.1,hx.2.1⟩
  intro l m n x y z hx hy hz he
  obtain ⟨l₁,l₂⟩ := hmem _ _ hx
  obtain ⟨m₁,m₂⟩ := hmem _ _ hy
  obtain ⟨n₁,n₂⟩ := hmem _ _ hz
  change S2 l m n
  rw [← l₂,← m₂,← n₂]
  exact ((h x y z he).2 (l₁.trans m₁.symm) (m₁.trans n₁.symm)).1

lemma last_only (B : Has V D (Part ok π i 2) b) : Has V D (half ok π i 1) b :=
  B.weaken fun x hx => ⟨hx.1,by rw [hx.2]; exact ⟨rfl,rfl⟩⟩

end Junction

/-- A physical signed alphabet or a refinement such as the four-role H. -/
structure Base (α : Type) where
  M : Model α
  w : α → ℝ
  role : α → Fin 3
  project : ∀ x y z, M.H x y z → Ak 2 (role x) (role y) (role z)

namespace Base
variable (B : Base α) (v : ℕ → ℝ)

abbrev Raw (α : Type) := α × Finset ℕ

def cell (x : Raw α) : Orders.Cell ℕ := (B.role x.1,x.2)

def host : Host (Raw α) where
  H x y z := B.M.H x.1 y.1 z.1 ∧ ∀ j, S2 (digit j (B.cell x)) (digit j (B.cell y)) (digit j (B.cell z))
  w x := (∏ j ∈ x.2, v j) * B.w x.1

def inSet (J : Finset ℕ) (x : Raw α) := x.2 ⊆ J

def atLabel (J : Finset ℕ) (e : Option ℕ) (i : Fin 3) (x : Raw α) :=
  inSet J x ∧ label e (B.cell x) = i

def Arm (V : Global T) (J : Finset ℕ) (e : Option ℕ) (i : Fin 3) (r : ℝ) :=
  Has V (B.host v) (B.atLabel J e i) r

def along (e : Option ℕ) (j : ℕ) (x : Raw α) := path e j (B.cell x)

variable {B v} {J : Finset ℕ} {e : Option ℕ} {j : ℕ} {i : Fin 3}

lemma physical_of {x y z : Raw α} (h : (B.host v).H x y z) :
    physical (B.cell x) (B.cell y) (B.cell z) := ⟨B.project _ _ _ h.1,h.2⟩

lemma reads : Reads (B.host v) (B.along e j) :=
  fun _ _ _ h => last_projection _ _ (physical_of h)

def setZero (j : ℕ) (x : Raw α) : Raw α := (x.1,insert j x.2)

lemma erase_zero (hj : j ∉ J) {x : Raw α} (hx : inSet J x) :
    drop j (B.cell (setZero j x)) = B.cell x := by
  have h : j ∉ x.2 := fun m => hj (hx m)
  simp [drop,cell,setZero,h]

lemma lift_zero (hj : j ∉ J) (hv : 0 < v j) {p : Raw α → Prop}
    (A : B.Arm v V J e i a)
    (mem : ∀ x, B.atLabel J e i x → p (setZero j x)) :
    Has V (B.host v) p (v j*a) := by
  apply Has.scaled A hv (setZero j) mem
  · intro x y z hx hy hz he
    refine ⟨he.1,?_⟩
    have h := physical_drop j (physical_of he)
    rw [erase_zero hj hx.1,erase_zero hj hy.1,erase_zero hj hz.1] at h
    exact h.2
  · intro x hx
    have h : j ∉ x.2 := fun m => hj (hx.1 m)
    simp [host,setZero,Finset.prod_insert h,mul_assoc]

lemma doubled (hj : j ∉ J) (hv : 0 < v j) (hi : i ≠ 0)
    (A : B.Arm v V J none i a) :
    Has V (B.host v) (Part (inSet (insert j J)) (B.along e j) (advance i) 0) (v j*a) := by
  apply lift_zero hj hv A
  intro x hx
  have he : ordinary (B.cell x) = i := hx.2
  have hn : state e (B.cell x) ≠ 0 := by
    intro hz
    rw [← initial_state e _,hz] at he
    exact hi he.symm
  refine ⟨Finset.insert_subset_insert _ hx.1, ?_⟩
  unfold along path
  rw [erase_zero hj hx.1]
  have hd : digit j (B.cell (setZero j x)) = 0 := by simp [digit,cell,setZero]
  simp [hd,step,hn,initial_state,he]

lemma middle (hj : j ∉ J) (hv : 0 < v j) (A : B.Arm v V J none 0 a) :
    Has V (B.host v) (Part (inSet (insert j J)) (B.along e j)
      (if e = some j then 2 else 1) 1) (v j*a) := by
  apply lift_zero hj hv A
  intro x hx
  refine ⟨Finset.insert_subset_insert _ hx.1, ?_⟩
  have he := (ordinary_zero _).mp hx.2
  have hs : state e (B.cell x) = 0 := by
    rw [he]
    cases e <;> simp [state,centre,ordinary,moved]
  unfold along path
  rw [erase_zero hj hx.1]
  have hd : digit j (B.cell (setZero j x)) = 0 := by simp [digit,cell,setZero]
  simp [hd,step,hs]

lemma kept (hj : j ∉ J) (A : B.Arm v V J e i a) :
    Has V (B.host v) (Part (inSet (insert j J)) (B.along e j) i 2) a := by
  apply Has.weaken A
  intro x hx
  have hn : j ∉ x.2 := fun m => hj (hx.1 m)
  have hd : digit j (B.cell x) = 1 := by simp [digit,cell,hn]
  have hdrop : drop j (B.cell x) = B.cell x := by simp [drop,cell,hn]
  refine ⟨Finset.Subset.trans hx.1 (Finset.subset_insert _ _),?_⟩
  simp [along,path,step,hd,hdrop,changed_state,hx.2]

lemma unmarked (hj : j ∉ J) (A : B.Arm v V J none i a) :
    B.Arm v V J (some j) i a := by
  apply Has.weaken A
  intro x hx
  have hn : B.cell x ≠ (0,{j}) := by
    intro he
    have h : j ∈ (B.cell x).2 := by rw [he]; simp
    exact hj (hx.1 h)
  exact ⟨hx.1,by simpa [label,moved,hn] using hx.2⟩

lemma finish {r : ℝ} (H : Has V (B.host v)
    (fun x => inSet (insert j J) x ∧ (B.along e j x).1 = i) r) :
    B.Arm v V (insert j J) e i r := by
  apply H.weaken
  intro x hx
  exact ⟨hx.1, (path_label e j (B.cell x)).symm.trans hx.2⟩

/-- The step where the centre is moved into the retained arm. -/
theorem append_sum (hj : j ∉ J) (hv : 0 < v j) {r : Fin 3} (hr : r ≠ 0)
    (he : (if e = some j then (2 : Fin 3) else 1) = advance r)
    (A : B.Arm v V J none 0 a) (C : B.Arm v V J none r c)
    (K : B.Arm v V J e (advance r) b) :
    B.Arm v V (insert j J) e (advance r) (Binary.S V (v j*c) (v j*a+b)) := by
  have h := middle (e := e) hj hv A
  rw [he] at h
  exact finish (join reads (doubled hj hv hr C) (independent_sum reads h (kept hj K)))

theorem append (hj : j ∉ J) (hv : 0 < v j) {r : Fin 3} (hr : r ≠ 0)
    (C : B.Arm v V J none r c) (K : B.Arm v V J e (advance r) b) :
    B.Arm v V (insert j J) e (advance r) (Binary.S V (v j*c) b) :=
  finish (join reads (doubled hj hv hr C) (last_only (kept hj K)))

end Base
end Shannon.Schedule
