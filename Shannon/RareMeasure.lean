module

public import Shannon.RarePlane
public import Shannon.RareCounts

@[expose] public section

/-!
# From the six-bit checks to arbitrary planes

Every physical line determines a common lower generator or three
successive generators. In either case an extension can be replaced by
itself plus the generator without affecting the list of readings.
-/

noncomputable section
namespace Shannon.Layer.Active.Rare
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {X Y Z : Flag E} {U : Space E} {x y z : E} {a : Rows 6 E}

def atFlag (a : Rows 6 E) (X : Flag E) := (draw a (gen X.1),draw a (ext X))

def tiles (a : Rows 6 E) (X : Flag E) : List Tile :=
  read (atFlag a X).1 (atFlag a X).2

def selector (a : Rows 6 E) (U : Space E) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, use (draw a x) (draw a y) = true

lemma contributes (h : Dims 1 X) (a : Rows 6 E) :
    selector a X.2 ↔ keptUpper (atFlag a X) = true := by
  constructor
  · intro p
    exact p _ (h.1 (basis h.2.1).1) _ h.ext.1
  intro g
  have mem (x : E) (hx : x ∈ X.2) :
      draw a x ∈ span (draw a (gen X.1)) (draw a (ext X)) := by
    rcases plane h hx with e|e|e|e <;> simp [e,span]
  exact fun x hx y hy => use_span _ _ g _ (mem x hx) _ (mem y hy)

lemma measure (h : Dims 1 X) (p : Test) :
    𝔼 a, ind (p (atFlag a X) = true) = (count p : ℝ)/4096 := by
  have hc : Fintype.card (Bit × Bit) = 4096 := by
    rw [Fintype.card_prod]
    norm_num [Bit,Vector,Flags.F,ZMod.card]
  have e (u : Bit × Bit) : ind (p u=true) = ((if p u then 1 else 0 : ℕ) : ℝ) := by
    cases hu : p u <;> simp [ind]
  unfold atFlag
  rw [images_pair (basis h.2.1).2.1 (outside h) (fun u => ind (p u=true))]
  rw [Fintype.expect_eq_sum_div_card,hc,count,Nat.cast_sum]
  simp_rw [e]
  rw [Nat.cast_ofNat]

theorem marginal : Marginal (E := E) 1 selector (3/4+3*(1/8)/8-(1/8)^2/8) := by
  intro U hU
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
    intro e; rw [e,finrank_bot] at hU; contradiction)
  have h : Dims 1 (adjoin ⊥ x,U) := by
    refine ⟨adjoin_le bot_le hx,?_,hU⟩
    change Module.finrank F (adjoin ⊥ x) = 1
    unfold adjoin
    rw [bot_sup_eq]
    exact finrank_span_singleton hx'
  rw [← show (count keptUpper:ℝ)/4096 = 3/4+3*(1/8)/8-(1/8)^2/8 by
    rw [upper_count]; norm_num,← measure h]
  exact mean_eq fun a => congrArg ind (propext (contributes h a))


def group (paths : List Path) (a : Rows 6 E) (X : Flag E) : Prop :=
  ∃ t ∈ tiles a X, t.1 ∈ paths

def tagged {m : ℕ} (p : Path) (f : Bit → Vector m) (x : Vector m)
    (a : Rows 6 E) (X : Flag E) : Prop :=
  ∃ t ∈ tiles a X, t.1=p ∧ f t.2=x

lemma allowed {paths : List Path} (h : Dims 1 X) (e : group paths a X) : selector a X.2 := by
  obtain ⟨t,ht,_⟩ := e
  exact (contributes h _).2 (include_read _ _ _ ht)

lemma group_measure (h : Dims 1 X) (p : Path) :
    𝔼 a, ind (group [p] a X) = (count (visit p) : ℝ)/4096 := by
  rw [← measure h]
  refine mean_eq fun a => congrArg ind (propext ?_)
  simp [group,tiles,visit,List.any_eq_true]

lemma tag_measure {m : ℕ} (h : Dims 1 X) (p : Path) (f : Bit → Vector m) (x : Vector m) :
    𝔼 a, ind (tagged p f x a X) = (count (label p f x) : ℝ)/4096 := by
  rw [← measure h]
  refine mean_eq fun a => congrArg ind (propext ?_)
  simp [tagged,tiles,label,List.any_eq_true]

omit [Finite E] in
lemma tag_mem {m : ℕ} {p : Path} {f : Bit → Vector m} {x : Vector m}
    (h : tagged p f x a X) : group [p] a X := by
  obtain ⟨u,hu,e,_⟩ := h
  exact ⟨u,hu,by simp [e]⟩

omit [Finite E] in
lemma tag_unique {m : ℕ} {p : Path} {f : Bit → Vector m} {x y : Vector m}
    (h : tagged p f x a X) (g : tagged p f y a X) : x=y := by
  obtain ⟨u,hu,e,hx⟩ := h
  obtain ⟨v,hv,b,hy⟩ := g
  have eq := unique _ _ u hu v hv (e.trans b.symm)
  rw [← hx,← hy,eq]

end Shannon.Layer.Active.Rare

