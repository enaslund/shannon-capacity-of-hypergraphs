module

public import Shannon.ReturnJoin
public import Shannon.TwinMass

@[expose] public section

/-!
# Expected price including the returning letters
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

lemma mass_two (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (P : Form E → Form E → Flag E → Prop) {p : ℝ}
    (hp : ∀ i ∈ s, 𝔼 a, 𝔼 b, ind (P a b (L i)) = p) :
    𝔼 a, 𝔼 b, ∑ i ∈ keep L s (P a b), w i = p * ∑ i ∈ s, w i := by
  simpa only [Fintype.expect_const] using
    mass_three w L s (fun a b (_ : Unit) => P a b)
      (fun i hi => by simp only [Fintype.expect_const]; exact hp i hi)

variable {X : Flag E}

lemma joins_prob (h : Dims (j+1) X) :
    𝔼 a, 𝔼 b, ind (joins a b X) = (1-dyad (j+1))*(1+dyad (j+2)) := by
  have eq (a b : Form E) : ind (joins a b X) =
      ind (hit a X.1) + ind (¬hit a X.2) * ind (hit b X.1) := by
    by_cases x : hit a X.1
    · simp [ind,joins,front,missed,x,x.mono h.1]
    by_cases t : hit a X.2 <;> simp [ind,joins,front,missed,t,x]
  simp_rw [eq,Finset.expect_add_distrib,Fintype.expect_const,← Fintype.expect_mul_expect,
    prob_hit h.2.1,prob_miss h.2.2]
  unfold dyad
  ring

lemma fresh_prob (h : Dims (j+1) X) :
    𝔼 a, 𝔼 b, ind (Fresh a b X) = (1-dyad (j+1))*dyad (j+2) := by
  have eq (a b : Form E) : ind (Fresh a b X) =
      (ind (¬hit a X.1) - ind (¬hit a X.2)) * ind (hit b X.1) := by
    by_cases x : hit a X.1
    · simp [ind,Fresh,x,x.mono h.1]
    by_cases t : hit a X.2 <;> simp [ind,Fresh,t,x]
  simp_rw [eq,← Fintype.expect_mul_expect,Finset.expect_sub_distrib,
    prob_hit h.2.1,prob_miss h.2.2,prob_miss h.2.1]
  unfold dyad
  rw [pow_succ _ (j+1)]
  ring

lemma wait_prob (h : Dims (j+1) X) :
    𝔼 a, 𝔼 b, ind (pending a b X) = (dyad (j+2))^2 := by
  have eq (a b : Form E) : ind (pending a b X) = ind (¬hit a X.2) * ind (¬hit b X.2) := by
    by_cases t : hit a X.2 <;> simp [ind,pending,missed,t]
  simp_rw [eq,← Fintype.expect_mul_expect,prob_miss h.2.2]
  rw [sq]; rfl

def amount (j : ℕ) (g l : ℝ) :=
  let y := dyad (j+2)
  (1-dyad (j+1))*((1+y+y^2)*g+y*l)

lemma ready_prob (h : Module.finrank F X.1 = j) :
    𝔼 a, 𝔼 b, ind (ready a b X) = 1-(dyad j)^2 := by
  have eq (a b : Form E) : ind (ready a b X) =
      1-ind (¬hit a X.1)*ind (¬hit b X.1) := by
    by_cases ha : hit a X.1 <;> by_cases hb : hit b X.1 <;> simp [ind,ready,front,ha,hb]
  simp_rw [eq,Finset.expect_sub_distrib,Fintype.expect_const,← Fintype.expect_mul_expect,prob_miss h]
  rw [dyad,sq]

/-- The activation row may be applied after either cut. Only the first
successful cut is charged. -/
private lemma TestBound.recover
    (H : TestBound k j V (flagOne (E := E) d) (markOne d) g l) (hd : d ≤ 1)
    (h : Marked (j+1) G L s m) (hm : ∀ i ∈ m, (L i).2 = (L i).1)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hn : 1 < n) :
    amount j g l * (∑ i ∈ s, w i) + payout V j * (∑ i ∈ m, w i) ≤
      𝔼 A : Draw E (n+1), trial V G w L s m (flagOne d) (markOne d) (read A) := by
  have e := mass_two w L s joins (fun _ hi => joins_prob (h.flags.dims hi))
  have v := mass_two w L s Fresh (fun _ hi => fresh_prob (h.flags.dims hi))
  have q := mass_two w L s pending (fun _ hi => wait_prob (h.flags.dims hi))
  have z := mass_two w L m ready (fun _ hi => ready_prob (h.dim hi))
  rw [first_row n (trial V G w L s m (flagOne d) (markOne d))]
  refine le_trans (b := (1-dyad (j+1))*g * (𝔼 a, 𝔼 r, ∑ i ∈ keep L s (pending a r), w i) +
    (g * (𝔼 a, 𝔼 r, ∑ i ∈ keep L s (joins a r), w i) +
     l * (𝔼 a, 𝔼 r, ∑ i ∈ keep L s (Fresh a r), w i)) +
    rate V * ((1-dyad j) * (𝔼 a, 𝔼 r, ∑ i ∈ keep L m (ready a r), w i)))
      (by rw [e,v,q,z]; unfold amount payout; exact le_of_eq (by ring)) ?_
  simp_rw [Finset.mul_expect,← Finset.expect_add_distrib]
  apply mean_le
  intro a
  refine le_trans ?_ (Fintype.expect_const (ι := Form E) _).le
  apply mean_le
  intro r
  have b := start h (p k rfl).1 hm a r
  have u := mass_mean w (after a r L) (keep L m (ready a r))
    (fun A : Draw E n => markOne d (read A)) (p := 1-dyad j)
    (fun _ hi => one_chance E j hd hn (b.base.dim hi))
  rw [← u,Finset.mul_expect]
  refine (add_le_add (add_le_add
    (H.wait (h.flags.sub (subset _ _ _)) (p.sub (subset _ _ _)) hw hn)
    (H.value b (charts h p a r) hw hn)) le_rfl).trans ?_
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  exact mean_le fun A => H.join (fun _ _ _ z t => hit.mono z t) h hm p hw a r (read A)

lemma TestBound.terminal
    (H : TestBound k j V (flagOne (E := E) d) (markOne d) g l) (hd : d ≤ 1) :
    Terminal k j V (flagOne (E := E) d) (markOne d) (amount j g l) (payout V j) := by
  intro β G L s m w n h p hw hn
  obtain _|n := n
  · omega
  let L' : β → Flag E := fun i => if i ∈ m then ((L i).1,(L i).1) else L i
  have hs (i) (hi : i ∈ s) : L' i = L i := ite_eq_right (h.dis hi)
  have hm (i) (hi : i ∈ m) : L' i = ((L i).1,(L i).1) := ite_eq_left hi
  have h' : Marked (j+1) G L' s m := by
    refine ⟨⟨fun i hi => ?_,?_⟩,h.dis,?_,?_⟩
    · rw [hs i hi]; exact h.flags.dims hi
    · intro i j k hi hj hk
      rw [hs i hi,hs j hj,hs k hk]
      exact h.flags.edges hi hj hk
    · intro i hi; rw [hm i hi]; exact h.dim hi
    · intro i j k hi hj hk e
      refine (h.pair hi hj hk e).imp_right ?_
      rintro ⟨sj,sk,eq,u⟩
      rw [hm i hi,hs j sj,hs k sk]
      exact ⟨sj,sk,eq,u⟩
  have y := H.recover hd h' (fun i hi => by rw [hm i hi]) (adjust p fun i hi => (hs i hi).symm)
    hw (by omega : 1 < n)
  rw [Finset.expect_sub_distrib,Fintype.expect_const,le_sub_iff_add_le]
  refine y.trans (mean_le fun A => cost_mono _ _ _ (Finset.union_subset_union ?_ ?_))
  · intro i hi
    obtain ⟨si,q⟩ := kept.mp hi
    rw [hs i si] at q
    exact kept.mpr ⟨si,q⟩
  · intro i hi
    obtain ⟨mi,q⟩ := kept.mp hi
    rw [hm i mi] at q
    exact kept.mpr ⟨mi,q⟩

def price (j : ℕ) (g l : ℝ) := (1-dyad (j+2))*amount j g l

lemma TestBound.plan (H : TestBound k j V (flagOne (E := E) d) (markOne d) g l)
    (hd : d ≤ 1) (hg : 0 ≤ g) (hl : 0 ≤ l) :
    Plan k j V (flagOne (E := E) d) (markOne d) (price j g l) (payout V j) := by
  refine Twin.plan (H.terminal hd) ?_
  exact mul_nonneg (divisor j).le (add_nonneg (mul_nonneg (by have := dyad_pos (j+2); positivity) hg)
    (mul_nonneg (dyad_pos _).le hl))

end Shannon.Layer.Active.Return
