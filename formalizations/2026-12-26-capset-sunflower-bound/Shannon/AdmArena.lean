module

public import Shannon.AdmPlan

@[expose] public section

/-!
# Products of regions and cost bounds

We distinguish upper bounds on whole alphabets from the lower estimates
carried by particular subsets. A realization of the cost supplies a
physical graph that simultaneously bounds every subset.
-/
noncomputable section
namespace Shannon.Adm.Partition

open Tensor Region
open scoped NNReal

variable {Ω : Graph}

variable {α β γ ι κ : Type} {D : Host α} {E : Host β} {V : Global Ω}
  {a b : ℝ} {H : Weak ι} {J : Weak κ}

def Costs (V : Global Ω) (D : Host α) (r : ℝ) : Prop :=
  ∃ G : Graph, V.val G ≤ r ∧ ∃ f : α → G.val.Letter,
    (∀ x y z, G.val.H (f x) (f y) (f z) → D.H x y z) ∧
    ∀ x, (G.val.mass (f x) : ℝ) = D.w x

lemma Costs.bound {p : α → Prop} (h : Costs V D a) (k : Can V D p b) : b ≤ a := by
  obtain ⟨G,hG,f,rel,wt⟩ := h
  exact (k.bound G f (fun x y z _ _ _ => rel x y z) (fun x _ => wt x)).trans hG

lemma Costs.map (h : Costs V D a) (f : β → α)
    (rel : ∀ x y z, D.H (f x) (f y) (f z) → E.H x y z)
    (wt : ∀ x, D.w (f x) = E.w x) : Costs V E a := by
  obtain ⟨G,hG,g,lift,w⟩ := h
  exact ⟨G,hG,g ∘ f,fun _ _ _ e => rel _ _ _ (lift _ _ _ e),fun x => (w _).trans (wt x)⟩

def together (H : Weak ι) (J : Weak κ) : Weak (ι × κ) :=
  fun x y z => H x.1 y.1 z.1 ∧ J x.2 y.2 z.2

instance [∀ i j k, Decidable (H i j k)] [∀ i j k, Decidable (J i j k)]
    (x y z : ι × κ) : Decidable (together H J x y z) := by unfold together; infer_instance

def cross (D : Host α) (E : Host β) : Host (α × β) :=
  ⟨together D.H E.H,fun x => D.w x.1 * E.w x.2⟩

lemma Costs.cross (hd : Costs V D a) (he : Costs V E b) :
    Costs V (Partition.cross D E) (a*b) := by
  obtain ⟨G,hG,f,r,w⟩ := hd
  obtain ⟨U,hU,g,s,v⟩ := he
  let X := Signed.product G U
  refine ⟨X,?_,fun x => (f x.1,g x.2),fun _ _ _ k => ⟨r _ _ _ k.1,s _ _ _ k.2⟩,?_⟩
  · rw [V.multiply G U X rfl]
    exact mul_le_mul hG hU (V.pos _).le ((V.pos _).le.trans hG)
  · intro x
    change ((G.val.mass _ * U.val.mass _ : ℝ≥0) : ℝ) = D.w _ * E.w _
    rw [NNReal.coe_mul,w,v]

lemma cross_can {p : α → Prop} {q : β → Prop} {r : α × β → Prop}
    (hd : Can V D p a) (he : Can V E q b) (mem : ∀ x y, p x → q y → r (x,y)) :
    Can V (cross D E) r (a*b) :=
  hd.mul he Prod.mk mem (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ => rfl)

lemma Projects.cross {π : α → ι} {ρ : β → κ} (hd : Projects D H π)
    (he : Projects E J ρ) :
    Projects (Partition.cross D E) (together H J) (Prod.map π ρ) :=
  fun _ _ _ h => ⟨hd _ _ _ h.1,he _ _ _ h.2⟩

def ground (M : Model ι) (w : ι → ℝ) : Host ι := ⟨M.H,w⟩

lemma ground_cost [Fintype ι] (V : Global Ω) (M : Model ι) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, 0 < w i) :
    Costs V (ground M w) (M.price V w) := by
  rw [M.eq V hp]
  exact ⟨M.graph w hp,le_rfl,id,fun _ _ _ h => h,fun i => Real.coe_toNNReal _ (hw i)⟩

lemma ground_all [Fintype ι] (V : Global Ω) (M : Model ι) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    Can V (ground M w) (fun _ => True) (M.price V w) :=
  Can.gate M (P := fun i j => j = i)
    (fun i => Can.point rfl (hw i) rfl) (fun _ _ _ => trivial)
    (by rintro _ _ _ _ _ _ rfl rfl rfl h; exact h)

lemma ground_project (M : Model ι) (w : ι → ℝ) : Projects (ground M w) M.H id :=
  fun _ _ _ h => h

def Nonneg {ι : Type} (w : ι → ℝ) := ∀ i, 0 ≤ w i

lemma whole (M : Model ι) [Fintype ι] (V : Global Ω) {w : ι → ℝ}
    (hw : Nonneg w) (hp : M.price V w = 1) :
    Costs V (ground M w) 1 ∧ Can V (ground M w) (fun _ => True) 1 := by
  have he : ∃ i, 0 < w i := by
    by_contra h
    rw [Model.price,dite_eq_right h] at hp
    exact zero_ne_one hp
  rw [← hp]
  exact ⟨ground_cost V M hw he,ground_all V M hw⟩

lemma singleton (V : Global Ω) {w : ι → ℝ} (M : Model ι) (hw : Nonneg w) (i : ι) :
    Covers V (ground M w) id [i] (w i) :=
  Can.point (x := i) (List.mem_singleton_self _) (hw i) rfl

end Shannon.Adm.Partition
