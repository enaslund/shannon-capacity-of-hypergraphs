module

public import Shannon.AdmValMerge

@[expose] public section

/-!
# Reintroducing the full mask of the six-site factor

In a product with one marked factor, first omit its special letter.
Then add the single word using that letter and ordinary zeroes everywhere
else. On this restriction the parity classes and the extra word project
to the same four-role shell again.
-/

namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

def eligible (r : Area) (x : Site) := x.1 = 1 → colour r.bits x.2 = 0

def project (z : Fin 4 × Sign) : Fin 4 :=
  if z.1 = 1 then 1 else ![0,3,2] (combine (stamp z.1,z.2))

def role (r : Area) (x : Site) := project (x.1,colour r.bits x.2)

local instance (x y z : Fin 4) : Decidable (Seeds.H x y z) := by unfold Seeds.H; infer_instance

variable {Ω : Graph} {V : Global Ω} {w : Assignment} {r s : Area} {a : ℝ}
  {i : Fin 4} {j : Sign}

private def legal (x y z : Fin 4 × Sign) : Prop :=
  (x.1 = 1 → x.2 = 0) → (y.1 = 1 → y.2 = 0) →
      (z.1 = 1 → z.2 = 0) → Seeds.H x.1 y.1 z.1 → Ak 2 x.2 y.2 z.2 →
      Seeds.H (project x) (project y) (project z)

private instance (x y z : Fin 4 × Sign) : Decidable (legal x y z) := by
  unfold legal
  infer_instance

set_option maxHeartbeats 1600000 in
lemma role_rel (hr : r.mark = true) (x y z : Site) (hx : eligible r x)
    (hy : eligible r y) (hz : eligible r z) (h : (product w r).H x y z) :
    Seeds.H (role r x) (role r y) (role r z) := by
  have g : ∀ x y z, legal x y z := by decide +kernel
  have k : Seeds.H x.1 y.1 z.1 := by
    have l := h.1
    rw [hr] at l
    exact l
  exact g (x.1,_) (y.1,_) (z.1,_) hx hy hz k (colour_project w r.bits _ _ _ h.2)

lemma restore (hr : r.mark = true) (x : Site) (hx : eligible r x) :
    name r x = stamp (role r x) := by
  simp only [name,hr,↓reduceIte,role]
  exact (by decide : ∀ a b, (a = 1 → b = 0) →
    combine (stamp a,b) = stamp (project (a,b))) _ _ hx

def Carried (V : Global Ω) (w : Assignment) (r : Area) (i : Fin 4) (a : ℝ) :=
  Can V (product w r) (fun x => eligible r x ∧ role r x = i) a

lemma Class.carried (h : Class V w r true j.val a) (hr : r.mark = true) :
    Carried V w r (![0,3,2] j) a := by
  refine Can.weaken h fun x hx => ?_
  have e : name r x = j := by fin_cases j <;> exact List.mem_singleton.mp hx.2
  have k := hx.1 hr rfl
  refine ⟨fun u => (k u).elim,?_⟩
  rw [← e]
  simp [role,project,k,name,hr]

lemma Class.extra (h : Class V w r true 0 a) (hr : r.mark = true) :
    Carried V w r 1 ((1/6)*a) := by
  have central (x : Site) (hx : keep r true x ∧ name r x ∈ part 0) :
      x.1 = 0 ∧ colour r.bits x.2 = 0 := by
    have g : name r x = 0 := List.mem_singleton.mp hx.2
    simp only [name,hr,↓reduceIte] at g
    exact (by decide : ∀ a b, combine (stamp a,b) = 0 → a = 0 ∧ b = 0) _ _ g
  rcases h with h|h
  · exact Or.inl (by simp [h])
  refine Or.inr (h.scaled (by norm_num) (fun x => (1,x.2)) ?_ ?_ ?_)
  · intro x hx
    exact ⟨fun _ => (central x hx).2,by simp [role,project]⟩
  · intro x y z hx hy hz t
    refine ⟨?_,t.2⟩
    rw [hr,(central x hx).1,(central y hy).1,(central z hz).1]
    exact Schedule.shell.diag _
  · intro x hx
    simp [product,cross,hr,markSpace,ground,(central x hx).1]

def hdigit (i : ℕ) : Fin 4 × Sign := (Fin.ofNat 4 (i/3),Fin.ofNat 3 i)
def hlabels (i : ℕ) := [hdigit i]

def carryCheck (j : ℕ) (t : Tree) :=
  t.check hlabels (together Seeds.H (Ak 2)) &&
    decide (∀ u ∈ t.labels hlabels, combine (stamp u.1,u.2) ∈ part j)

def mass {α : Type} (mul : α → α → α) (p : Fin 4 → α) (q : Sign → α) (i : ℕ) :=
  mul (p (hdigit i).1) (q (hdigit i).2)

theorem carry {k : ℕ} {x : Fin 4 → ℝ} {y : Sign → ℝ} {t : Tree}
    (d : r.Separate s) (hr : r.mark = true)
    (hx : ∀ i, Carried V w r i (x i)) (hy : ∀ j : Sign, Class V w s false j.val (y j))
    (h : carryCheck k t = true) :
    Class V w (r.join s) false k (t.run (exactPrices V) (mass (· * ·) x y)) := by
  simp only [carryCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  let p := fun z : Site × Site => eligible r z.1
  let π := Prod.map (role r) (name s)
  have hh (i : ℕ) : Can V (cross (product w r) (product w s))
      (fun z => p z ∧ π z ∈ hlabels i) (mass (· * ·) x y i) := by
    refine cross_can (hx (hdigit i).1) (hy (hdigit i).2) fun a b ha hb => ?_
    have f : name s b = (hdigit i).2 := by
      have g := hb.2
      generalize (hdigit i).2 = j at g ⊢
      fin_cases j <;> exact List.mem_singleton.mp g
    exact ⟨ha.1,List.mem_singleton.mpr (Prod.ext ha.2 f)⟩
  have m := on_region (D := cross (product w r) (product w s)) (p := p)
    (H := together Seeds.H (Ak 2)) (π := π) t
    (fun x y z a b c u => ⟨role_rel hr _ _ _ a b c u.1,named w s _ _ _ u.2⟩) hh h.1
  apply connect_can d m
  intro x y v
  refine ⟨by simp [keep],?_⟩
  rw [name_connect d,restore hr _ v.1]
  exact h.2 _ v.2

end Shannon.AdmVal
