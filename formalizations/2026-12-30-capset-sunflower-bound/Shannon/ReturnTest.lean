module

public import Shannon.ReturnInitial
public import Shannon.TwinEnd

@[expose] public section

/-!
# Activation by a single row or a pair of rows
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


open Chain
open Chain.Twin
variable {P Q : Test E} {a b r : Form E} {x : β → Prop} {f : β → E} {l D : ℝ}

def extra (P : Test E) (A : Rows E) (X : Flag E) := P A (X.1,X.1)

def stage (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m t : Finset β) (P Q : Test E) (A : Rows E) :=
  net V G w (keep L s (P A) ∪ keep L t (extra P A)) (keep L m (Q A))

structure TestBound (k j : ℕ) (V : Global cap) (P Q : Test E) (g l : ℝ) : Prop where
  mono : ∀ ⦃A X Y⦄, P A X → X.2 ≤ Y.2 → P A Y
  value : ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m t : Finset β⦄
    ⦃x : β → Prop⦄ ⦃f : β → E⦄ ⦃r : Form E⦄ ⦃w : β → ℝ⦄ ⦃n⦄,
    Pack j G L s m t x f r → Charts k G L s x → (∀ i, 0 ≤ w i) → 1 < n →
    g * (∑ i ∈ s, w i) + l * (∑ i ∈ t, w i) ≤
      𝔼 A : Draw E n, stage V G w L s m t P Q (read A)

lemma basic (H : Bound E k V j g l) (hd : d ≤ 1) :
    TestBound k j V (flagOne (E := E) d) (markOne d) g l := by
  refine ⟨fun _ _ _ p e => hit.mono p e,?_⟩
  intro β G L s m t x f r w n h p hw hn
  let C (a : Form E) := net V G w (keep L s (active a) ∪ keep L t (front a)) (keep L m (front a))
  change _ ≤ 𝔼 A : Draw E n, C (read A d)
  rw [mean_one hn hd C]
  simp only [C,net,Finset.expect_sub_distrib,← Finset.mul_expect]
  have e := mass_mean w L m front (p := 1-1/2^j) (fun _ hi => prob_hit (h.base.dim hi))
  rw [e,le_sub_iff_add_le,← mul_assoc,add_right_comm]
  rw [show (fun a => cost V G w (keep L s (active a) ∪ keep L t (front a) ∪ keep L m (front a))) =
    fun a => cost V G w (total L s m t a) by funext a; rw [total,selected,Finset.union_right_comm]; rfl]
  exact H h p hw

variable {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop} {v : ℝ}

lemma joint (hg : Bound E k V d g l) (hv : LowValue (some k) V d χ v) :
    let y : ℝ := 1/2^(d+1)
    TestBound k (d+1) V (flagTwo (E := E)) fullTwo ((1-y)*(g+y*v/2)) ((1-y)*l) := by
  intro y
  refine ⟨fun _ _ _ p e => ⟨p.1.mono e,p.2.mono e⟩,?_⟩
  intro β G L s m t x f r w n h p hw hn
  simp only [stage,net,Finset.expect_sub_distrib,← Finset.mul_expect]
  have e := mass_mean w L m (fun A : Draw E n => fullTwo (read A))
    (fun _ hi => two_chance E d hn (h.base.dim hi))
  rw [e,le_sub_iff_add_le]
  refine le_trans ?_ ((h.rise_mean p hw hg hv).trans ?_)
  · unfold y dyad; exact le_of_eq (by ring)
  let C (a b : Form E) := cost V G w (keep L s (fun X => hit a X.2 ∧ hit b X.2) ∪
      keep L t (fun X => hit a X.1 ∧ hit b X.1) ∪ keep L m (Full (a+b) a))
  have eq (a b : Form E) : C a b =
      cost V G w (keep L s (fun X => hit a X.2 ∧ hit (a+b+a) X.2) ∪
        keep L t (fun X => hit a X.1 ∧ hit (a+b+a) X.1) ∪ keep L m (Full (a+b) a)) := by
    rw [add_right_comm,show a+a = 0 by ext; simp [double],zero_add]
  change _ ≤ 𝔼 A : Draw E n, C (read A 0) (read A 1)
  rw [mean_two hn C]
  simp_rw [eq]
  rw [shear (fun a b => cost V G w (keep L s (fun X => hit b X.2 ∧ hit (a+b) X.2) ∪
      keep L t (fun X => hit b X.1 ∧ hit (a+b) X.1) ∪ keep L m (Full a b)))]
  refine mean_le fun a => mean_le fun b => ?_
  rw [← Fintype.expect_const (ι := γ) (cost _ _ _ _)]
  refine mean_le fun c => (h.arm r a b (χ c) V hw).trans (cost_mono V G w ?_)
  intro i hi
  simp only [placed,Finset.mem_union,kept] at hi ⊢
  rcases hi with ((⟨hi,q,_⟩|y')|⟨hi,z⟩)
  · have f := (h.base.flags.dims hi).1
    have u : Arm a b (χ c) (L i) := q
    exact .inl (.inl ⟨hi,u.elim (fun w => w.2.mono inf_le_left)
      (fun w => w.2.1.mono f),u.active f⟩)
  · exact .inr y'
  · have u : Ride r a b (L i).1 := z
    exact .inl (.inr ⟨hi,u.2.mono inf_le_left,u.active⟩)

end Shannon.Layer.Active.Return
