module

public import Shannon.ReturnValue

@[expose] public section

/-!
# Counting the surviving returns in a positive arm
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {x : β → Prop} {f : β → E} {r : Form E} {c q v p l : ℝ}
    {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop}


def Bound (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (n : ℕ) (V : Global cap) (d : ℕ) (g l : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m t : Finset β⦄
    ⦃x : β → Prop⦄ ⦃f : β → E⦄ ⦃r : Form E⦄ ⦃w : β → ℝ⦄,
    Pack d G L s m t x f r → Charts n G L s x → (∀ i, 0 ≤ w i) →
    g * (∑ i ∈ s, w i) + rate V * (1-1/2^d) * (∑ i ∈ m, w i) + l * (∑ i ∈ t, w i) ≤
      𝔼 a, cost V G w (total L s m t a)

omit [Nonempty γ] in
lemma Pack.low (h : Pack (d+1) G L s m t x f r) (p : Charts n G L s x)
    (hw : ∀ i, 0 ≤ w i) (hv : LowValue (some n) V d χ v) :
    ((1/2^(d+1))/2)*(1-1/2^(d+1))*v*(∑ i ∈ s, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, cost V G w (keep L s (Low a b (χ c))) := by
  have h₁ := hv (h.base.flags.sub (Finset.filter_subset _ _)) p.1 hw
  have h₂ := hv (h.base.flags.sub (Finset.filter_subset _ _)) p.2 hw
  have z := add_le_add h₁ h₂
  rw [← mul_add,Finset.sum_filter_add_sum_filter_not] at z
  refine z.trans ?_
  simp_rw [← Finset.expect_add_distrib]
  refine mean_le fun a => mean_le fun b => mean_le fun c => sum_cost V hw
    (fun _ hi => kept.mpr ⟨(Finset.mem_filter.mp (kept.mp hi).1).1,(kept.mp hi).2⟩)
    (fun _ hi => kept.mpr ⟨(Finset.mem_filter.mp (kept.mp hi).1).1,(kept.mp hi).2⟩) h.symm ?_ ?_
  · intro i j k hi hj hk e
    obtain ⟨hi,_⟩ := Finset.mem_filter.mp (kept.mp hi).1
    obtain ⟨hj,rj⟩ := Finset.mem_filter.mp (kept.mp hj).1
    obtain ⟨hk,rk⟩ := Finset.mem_filter.mp (kept.mp hk).1
    exact rk (h.kinds hj hk hi (h.symm.rot e) rj)
  · intro i j k hi hj hk e
    obtain ⟨hi,ri⟩ := Finset.mem_filter.mp (kept.mp hi).1
    obtain ⟨hj,_⟩ := Finset.mem_filter.mp (kept.mp hj).1
    obtain ⟨hk,rk⟩ := Finset.mem_filter.mp (kept.mp hk).1
    exact ri (h.kinds hk hi hj (h.symm.rot (h.symm.rot e)) rk)

lemma Pack.high (h : Pack (d+1) G L s m t x f r) (p : Charts n G L s x)
    (hw : ∀ i, 0 ≤ w i) (hg : Bound E n V d g l) :
    let y : ℝ := 1/2^(d+1)
    (1-y)*g*(∑ i ∈ s, w i) + (1-y)*(1-2*y)*rate V*(∑ i ∈ m, w i) +
      (1-y)*l*(∑ i ∈ t, w i) ≤
      𝔼 a, 𝔼 b, cost V G w (highPiece L s m a b ∪ keep L t (run r a b)) := by
  intro y
  have ma : 𝔼 a, ∑ i ∈ keep L s (front a), w i = (1-y)*(∑ i ∈ s, w i) :=
    mass_mean w L s front fun _ hi => prob_hit (h.base.flags.dims hi).2.1
  have mb : 𝔼 a, ∑ i ∈ keep L m (front a), w i = (1-y)*(∑ i ∈ m, w i) :=
    mass_mean w L m front fun _ hi => prob_hit (h.base.dim hi)
  have mc : 𝔼 a, ∑ i ∈ keep L t (advance r a), w i = (1-y)*(∑ i ∈ t, w i) :=
    mass_mean w L t (advance r) fun _ hi => prob_hit (rank_cut (h.live hi) (h.dim hi))
  rw [show 2*y = 1/2^d by unfold y; rw [pow_succ]; ring]
  refine le_trans (b := g * (𝔼 a, ∑ i ∈ keep L s (front a), w i) +
      rate V * (1-1/2^d) * (𝔼 a, ∑ i ∈ keep L m (front a), w i) +
      l * (𝔼 a, ∑ i ∈ keep L t (advance r a), w i))
    (by rw [ma,mb,mc]; exact le_of_eq (by ring)) ?_
  simp_rw [Finset.mul_expect,← Finset.expect_add_distrib]
  apply mean_le
  intro a
  obtain ⟨z,k⟩ := h.cut a
  refine (hg k (p.cut h.base.flags a) hw).trans (mean_le fun b => cost_mono _ _ _ ?_)
  intro i hi
  simp only [total,selected,highPiece,Finset.mem_union,kept] at hi ⊢
  rcases hi with ((⟨⟨hi,ha⟩,hb⟩|⟨⟨hi,ha⟩,hb⟩)|⟨⟨hi,ha⟩,hb⟩)
  · exact .inl (.inl ⟨hi,ha,hb⟩)
  · exact .inl (.inr ⟨hi,ha,hb⟩)
  · exact .inr ⟨hi,ha,hb⟩

lemma Pack.rise_mean (h : Pack (d+1) G L s m t x f r) (p : Charts n G L s x)
    (hw : ∀ i, 0 ≤ w i) (hg : Bound E n V d g l) (hv : LowValue (some n) V d χ v) :
    let y : ℝ := 1/2^(d+1)
    (∑ i ∈ s, w i)*((1-y)*(g+y*v/2)) + (∑ i ∈ m, w i)*((1-y)*(1-2*y)*rate V) +
      (1-y)*l*(∑ i ∈ t, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, rise V G w L s m t r a b (χ c) := by
  intro y
  simp_rw [rise,Finset.expect_add_distrib,Fintype.expect_const]
  exact le_trans (by unfold y; ring_nf; exact le_rfl)
    (add_le_add (h.high p hw hg) (h.low p hw hv))

end Shannon.Layer.Active.Return
