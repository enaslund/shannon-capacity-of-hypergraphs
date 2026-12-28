module

public import Shannon.ActiveReduction

@[expose] public section

/-!
# Initial values of the row recurrence

In lower dimension zero the flags are nonzero points, and every proper
edge has sum zero. The selected points after a row test are independent.
In dimension one use the selector that keeps every point, so that its
expected value fraction is the point bound q itself.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]

lemma Dims.bottom {X : Flag E} (h : Dims 0 X) : X.1 = ⊥ :=
  Submodule.finrank_eq_zero.mp h.2.1

lemma Dims.one {X : Flag E} (h : Dims 0 X) : ∃ x ∈ X.2, x ≠ (0 : E) := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro e
  have t := h.2.2
  rw [e,finrank_bot] at t
  contradiction

lemma common_zero {X Y Z : Flag E} (hx : Dims 0 X) (hy : Dims 0 Y)
    (e : Edge X Y Z) :
    ∃ x y z, x+y+z = (0:E) ∧ X.2 = adjoin ⊥ x ∧
      Y.2 = adjoin ⊥ y ∧ Z.2 = adjoin ⊥ z := by
  rcases e with ⟨T,x,y,z,t,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · have ht : T = ⊥ := hx.bottom
    exact ⟨x,y,z,t,by rw [← ht],by rw [← ht],by rw [← ht]⟩
  · obtain ⟨v,hv,hv'⟩ := hx.one
    have h : adjoin (adjoin T x) y ≤ ⊥ :=
      adjoin_le (le_of_eq hx.bottom) (le_of_eq hy.bottom (here T y))
    exact (hv' (h hv)).elim

lemma Edge.points {X Y Z : Flag E} (e : Edge X Y Z) (hx : Dims 0 X) (hy : Dims 0 Y)
    {x y z : E} (hm : x ∈ X.2) (hn : y ∈ Y.2) (ho : z ∈ Z.2)
    (h₁ : x ≠ 0) (h₂ : y ≠ 0) (h₃ : z ≠ 0) : x+y+z=0 := by
  obtain ⟨u,v,t,r,ex,ey,ez⟩ := common_zero hx hy e
  rw [ex] at hm
  rw [ey] at hn
  rw [ez] at ho
  have unique {x y : E} (h : x ∈ adjoin ⊥ y) (hx' : x ≠ 0) : x=y := by
    rcases cases_mem h with m|⟨a,ha,rfl⟩
    · exact (hx' m).elim
    · rw [show a=0 from ha,zero_add]
  rw [unique hm h₁,unique hn h₂,unique ho h₃,r]

lemma initial (E : Type) [AddCommGroup E] [Module F E] [Finite E] (V : Global T) :
    Bound E V 0 (1/2) := by
  intro β G L s w h hw
  have mass : (𝔼 a, ∑ i ∈ keep L s (active a), w i) = (1/2) * (∑ i ∈ s, w i) := by
    apply mass_mean w L s active
    intro i hi
    unfold active
    rw [prob_hit (h.dims hi).2.2]
    norm_num
  rw [← mass]
  refine mean_le fun a => (h.sub (subset _ _ _)).free V hw ?_
  intro i j k hi hj hk e
  obtain ⟨i',hx⟩ := kept.mp hi
  obtain ⟨j',hy⟩ := kept.mp hj
  have hz := (kept.mp hk).2
  obtain ⟨x,y,z,t,ex,ey,ez⟩ := common_zero (h.dims i') (h.dims j') e
  unfold active at hx hy hz
  rw [ex] at hx
  rw [ey] at hy
  rw [ez] at hz
  exact no_common t (fun g => g bot_le) hx hy hz


variable {ι : Type} [Fintype ι] {V : Global T} {q : ℝ}

lemma every_point (ι : Type) [Fintype ι] (hp : PointBound V q) :
    Valued (E := ι → F) (γ := Unit) V 0 (fun _ _ => True) q := by
  intro β G L s w h hw
  have eq : keep L s (fun _ => True) = s := by simp [keep]
  simp only [eq,Fintype.expect_const]
  choose P hm hn using fun i : s => (h.dims i.property).one
  rw [← Finset.sum_coe_sort]
  apply hp (block G s) (fun i => w i.val) P (fun _ => hw _) hn
  intro i j k e
  rcases h.edges i.property j.property k.property e with ⟨a,b⟩|g|g
  · exact .inl ⟨Subtype.ext a,Subtype.ext b⟩
  · exact .inr (g.points (h.dims i.property) (h.dims j.property)
      (hm i) (hm j) (hm k) (hn i) (hn j) (hn k))
  · right
    rw [add_right_comm]
    exact g.points (h.dims i.property) (h.dims k.property)
      (hm i) (hm k) (hm j) (hn i) (hn k) (hn j)

lemma first (ι : Type) [Fintype ι] (hp : PointBound V q) :
    Bound (ι → F) V 1 (activePrice V q 1) := by
  have p : Marginal (E := ι → F) (γ := Unit) 0 (fun _ _ => True) 1 := by
    intro T _; simp [ind]
  have h := reduce (initial (ι → F) V) p (every_point ι hp)
  have e : activePrice V q 1 =
      A V (1*(1/2^(0+1))^2/2) ((1-1/2^(0+1))*(1/2+(1/2^(0+1))*q/2))
        ((1-1/2^(0+1))*(1/2+(1/2^(0+1))*q/2)) + (1-1)*(1/2^(0+1))^2/2 := by
    rw [activePrice,sub_self,zero_mul,zero_div,add_zero,A,A,div_eq_inv_mul,
      ← signed.scale V _ (by norm_num : 0 ≤ (96 : ℝ)⁻¹)]
    congr 1
    funext i
    fin_cases i <;> simp <;> ring
  rw [e]
  exact h

lemma ordinary {d : ℕ} {g : ℝ} (h : Bound E V d g) :
    let x : ℝ := 1 / 2^(d+1)
    let t := (1-x)*(1+x/2)*g
    Bound E V (d+1) (A V ((1-x)*x^2/2) t t + x^3/2) := by
  intro x t
  have p : Marginal (E := E) d hit (1-x) := fun _ hT => prob_hit hT
  have rec' := reduce h p h
  change Bound E V (d+1) (A V ((1-x)*x^2/2) ((1-x)*(g+x*g/2)) ((1-x)*(g+x*g/2)) +
    (1-(1-x))*x^2/2) at rec'
  rw [show (1-x)*(g+x*g/2) = t by unfold t; ring,
      show (1-(1-x))*x^2/2 = x^3/2 by ring] at rec'
  exact rec'

theorem prices (ι : Type) [Fintype ι] (hp : PointBound V q) (b : ℕ) :
    Bound (ι → F) V b (activePrice V q b) := by
  induction b with
  | zero => rw [activePrice]; exact initial _ V
  | succ b ih =>
    cases b with
    | zero => exact first ι hp
    | succ b => rw [activePrice]; exact ordinary ih

end Shannon.Layer.Active

