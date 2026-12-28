module

public import Shannon.AdmValSpace

@[expose] public section

/-! # Combining signed classes while preserving a restriction on the words -/

noncomputable section
namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

variable {Ω : Graph} {V : Global Ω}

section Guard

variable {α ι : Type} {D : Host α} {p u : α → Prop} {a : ℝ}

private def restrictTo (D : Host α) (p : α → Prop) : Host {x // p x} :=
  ⟨fun x y z => D.H x y z, fun x => D.w x⟩

private lemma cut (h : Can V D (fun x => p x ∧ u x) a) :
    Can V (restrictTo D p) (fun x => u x.val) a := by
  rcases h with h|⟨ha,G,hG,⟨f⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨ha,G,hG,⟨fun i => ⟨f.f i,(f.member i).1⟩, fun i => (f.member i).2,
      f.lift,f.wt⟩⟩

private lemma release (h : Can V (restrictTo D p) (fun x => u x.val) a) :
    Can V D (fun x => p x ∧ u x) a :=
  h.embed Subtype.val (fun x hx => ⟨x.property,hx⟩) (fun _ _ _ _ _ _ => id) (fun _ _ => rfl)

/-- Project only on the part of the product that is used by the tree. -/
theorem on_region {π : α → ι} {H : Weak ι} [∀ i j k, Decidable (H i j k)]
    (t : Tree) {L : ℕ → List ι} {v : ℕ → ℝ}
    (pr : ∀ x y z, p x → p y → p z → D.H x y z → H (π x) (π y) (π z))
    (h : ∀ i, Can V D (fun x => p x ∧ π x ∈ L i) (v i))
    (e : t.check L H = true) :
    Can V D (fun x => p x ∧ π x ∈ t.labels L) (t.run (exactPrices V) v) := by
  apply release
  exact Tree.sound L H (π := π ∘ Subtype.val) (exact_honest V)
    (fun x y z => pr _ _ _ x.property y.property z.property)
    (fun i => cut (u := fun x => π x ∈ L i) (h i)) t e

end Guard

variable {w : Assignment} {r s : Area} {e : Bool} {i : ℕ}

lemma merge {x y : ℕ → ℝ} {t : Tree} (d : r.Separate s)
    (hx : ∀ j, Class V w r e j (x j)) (hy : ∀ j, Class V w s e j (y j))
    (h : classCheck i t = true) :
    Class V w (r.join s) e i (t.run (exactPrices V) (rectMass x y)) := by
  simp only [classCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  let p := fun z : Site × Site => keep r e z.1 ∧ keep s e z.2
  let π := Prod.map (name r) (name s)
  have hh (j : ℕ) : Can V (cross (product w r) (product w s))
      (fun z => p z ∧ π z ∈ classLabels j) (rectMass x y j) :=
    cross_can (hx (j/5)) (hy (j%5)) fun _ _ a b =>
      ⟨⟨a.1,b.1⟩,List.mem_flatMap.mpr ⟨_,a.2,List.mem_map.mpr ⟨_,b.2,rfl⟩⟩⟩
  have g := (named w r).cross (named w s)
  have m := on_region (H := column) (π := π) t
    (fun x y z _ _ _ => g x y z) hh h.1
  apply connect_can d m
  intro x y v
  exact ⟨keep_connect x y v.1.1 v.1.2,by rw [name_connect d]; exact h.2 _ v.2⟩

local instance (x y z : Fin 2) : Decidable (S2 x y z) := by unfold S2; infer_instance

lemma start (V : Global Ω) {j : ℕ} (hw : Nonneg (w j)) (e : Bool) (i : Sign) :
    Class V w ⟨2^j,false⟩ e i.val (w j i) := by
  refine Can.point (x := (0,fun _ => i)) ⟨by simp [keep],?_⟩ (hw i) ?_
  · simp only [name,Area.bits_one,colour_point]
    fin_cases i <;> decide
  · simp [product,cross,markSpace,space]

def marked : Area := ⟨0,true⟩

private lemma at_mark (V : Global Ω) (w : Assignment) (k : Fin 4) :
    Covers V (product w marked) Prod.fst [k] (![6,1,10,10] k) := by
  refine Can.point (x := (k,fun _ => 0)) (by simp) ?_ ?_
  · fin_cases k <;> norm_num
  · simp [product,cross,marked,markSpace,space,ground]

private lemma stamp_eq (z : Site) : name marked z = stamp z.1 := by
  have g : colour marked.bits z.2 = 0 := colour_zero.mpr (by simp [vacant,marked])
  simp only [name,g]
  exact (by decide : ∀ i : Fin 4, combine (stamp i,0) = stamp i) z.1

lemma initial_center (V : Global Ω) (w : Assignment) (e : Bool) :
    Class V w marked e 0 6 := by
  refine Can.weaken (at_mark V w 0) fun z hz => ?_
  simp only [List.mem_singleton] at hz
  rw [stamp_eq,hz]
  exact ⟨fun _ _ => by rw [hz]; decide,by decide⟩

lemma initial_even (V : Global Ω) (w : Assignment) (e : Bool) :
    Class V w marked e 1 10 := by
  refine Can.weaken (at_mark V w 3) fun z hz => ?_
  simp only [List.mem_singleton] at hz
  rw [stamp_eq,hz]
  exact ⟨fun _ _ => by rw [hz]; decide,by decide⟩

lemma initial_odd (V : Global Ω) (w : Assignment) : Class V w marked true 2 10 := by
  refine Can.weaken (at_mark V w 2) fun z hz => ?_
  simp only [List.mem_singleton] at hz
  rw [stamp_eq,hz]
  exact ⟨fun _ _ => by rw [hz]; decide,by decide⟩

local instance (x y z : Fin 4) : Decidable (Seeds.H x y z) := by unfold Seeds.H; infer_instance

lemma initial_full (V : Global Ω) (w : Assignment) :
    Class V w marked false 2 (S V 1 10) := by
  have g : Projects (product w marked) Seeds.H Prod.fst := fun _ _ _ h => h.1
  refine Can.weaken (sun_cover g (by decide) (at_mark V w 1) (at_mark V w 2)) fun z hz => ?_
  refine ⟨by simp [keep],?_⟩
  rw [stamp_eq]
  simp only [List.mem_append,List.mem_singleton] at hz
  rcases hz with hz|hz <;> rw [hz] <;> decide

end Shannon.AdmVal
