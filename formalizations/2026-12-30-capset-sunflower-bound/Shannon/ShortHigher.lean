module

public import Shannon.ShortArms

@[expose] public section

/-!
# Thinning at higher ranks

A miss of the upper cuts down the outside axes before the next
successful cut. On a proper edge the endpoints have equal outside
counts. We may therefore apply the selector at each count separately.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E β γ : Type} [AddCommGroup E] [Module F E] [Finite E] [Fintype γ] [Nonempty γ]
  {G : Model β} {L : β → Flag E} {s : Finset β} {K : Space E} {n d : ℕ} {C : Chart E β}
  {w : β → ℝ} {V : Global cap} {z : ℕ → ℝ} {χ : γ → Space E → Prop}

omit [Finite E] [Nonempty γ] in
private lemma aggregate (h : C.Fits G L s K) (v : Chart.Distinct G L s) (g : Symm G)
    (hw : ∀ i, 0 ≤ w i)
    (pay : ∀ t ⊆ s, ∀ r, C.Count t K r → LocalValue V G L t w χ (z r)) :
    ∑ i ∈ s, z (C.outside K i).card * w i ≤
      𝔼 a, cost V G w (keep L s fun X => χ a X.2) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · rw [Finset.sum_empty]; exact mean_nonneg _ fun _ => cost_nonneg _ _ _ _
  let r := (C.outside K i).card
  let p (j : β) := (C.outside K j).card = r
  let X := s.filter p
  let Y := s.filter fun j => ¬ p j
  have dx : X ⊆ s := Finset.filter_subset _ _
  have dy : Y ⊂ s := ⟨Finset.filter_subset _ _,fun e => (Finset.mem_filter.mp (e hi)).2 rfl⟩
  have ax : ∑ j ∈ X, z (C.outside K j).card * w j ≤
      𝔼 a, cost V G w (keep L X fun U => χ a U.2) := by
    have c : C.Count X K r := fun _ hj => (Finset.mem_filter.mp hj).2
    refine le_trans ?_ (pay _ dx r c)
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j hj => by rw [c hj])
  have ay := ih _ dy (h.sub dy.1) (v.sub dy.1) (fun t ht => pay _ (ht.trans dy.1))
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  refine (add_le_add ax ay).trans ?_
  rw [← Finset.expect_add_distrib]
  refine mean_le fun a => sum_cost V hw (Finset.filter_subset_filter _ dx)
    (Finset.filter_subset_filter _ dy.1) g ?_ ?_
  · intro j k l hj hk hl e
    obtain ⟨hj,_⟩ := kept.mp hj
    obtain ⟨hk,_⟩ := kept.mp hk
    obtain ⟨hl,_⟩ := kept.mp hl
    exact (Finset.mem_filter.mp hl).2 ((h.equal_count v g (dy.1 hl) (dx hj) (dx hk)
      (g.rot (g.rot e))).trans (Finset.mem_filter.mp hj).2)
  · intro j k l hj hk hl e
    obtain ⟨hj,_⟩ := kept.mp hj
    obtain ⟨hk,_⟩ := kept.mp hk
    obtain ⟨hl,_⟩ := kept.mp hl
    exact (Finset.mem_filter.mp hj).2 ((h.equal_count v g (dy.1 hj) (dx hl) (dy.1 hk)
      (g.swap (g.rot (g.rot e)))).trans (Finset.mem_filter.mp hl).2)

omit [Nonempty γ] in
/-- Credit a missed row at an arbitrary selector depth. -/
theorem low_thin (h : ∀ i, ScopedValue (E := E) (some i) V d χ (z i)) (n : ℕ) :
    LowValue (E := E) (some n) V d χ (bin n z) := by
  intro β G L s w f p hw
  obtain ⟨g,C,K,hc,c,v⟩ := p n rfl
  let t (a b : Form E) := keep L s (fun X => ¬hit a X.2 ∧ hit b X.1)
  let W (a : Form E) (i : β) := z (C.countAfter K a i) * w i
  have avg (a : Form E) :
      (𝔼 b, ∑ i ∈ t a b, W a i) = (1-1/2^(d+1)) * (∑ i ∈ keep L s (missed a), W a i) := by
    have eq (b : Form E) : t a b = keep L (keep L s (missed a)) (front b) := by
      ext i; simp only [t,kept,front,missed,and_assoc]
    simp_rw [eq]
    apply mass_mean (W a) L _ front
    intro i hi
    exact prob_hit (f.dims (kept.mp hi).1).2.1
  have av : (𝔼 a, ∑ i ∈ keep L s (missed a), W a i) =
      1/2^(d+1+1) * bin n z * (∑ i ∈ s, w i) := by
    simp only [keep,Finset.sum_filter]
    rw [Finset.expect_sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := hc.thin hi z
    rw [c hi,prob_miss (f.dims hi).2.2] at e
    rw [← e,Finset.expect_mul]
    exact mean_eq fun a => by by_cases p : hit a (L i).2 <;> simp [missed,ind,p,Chart.countAfter,W]
  refine le_trans (b := 𝔼 a, 𝔼 b, ∑ i ∈ t a b, W a i) ?_ ?_
  · simp_rw [avg,← Finset.mul_expect,av,pow_succ _ (d+1)]
    exact le_of_eq (by ring)
  refine mean_le fun a => mean_le fun b => ?_
  have sub : t a b ⊆ s := subset _ _ _
  have hit' : ∀ ⦃i⦄, i ∈ t a b → hit b (L i).1 := fun _ hi => (kept.mp hi).2.2
  have u := (hc.sub sub).miss (a := a) (fun _ hi => (kept.mp hi).2.1)
  have eq (i) (hi : i ∈ t a b) : C.outside (K ⊓ a.ker ⊓ b.ker) i =
      C.outside (K ⊓ a.ker) i := u.hit_eq hi ((hit' hi).mono (f.dims (sub hi)).1)
  have fs := f.after_cut b sub hit'
  have vs := v.front f b sub hit'
  have uc := u.cut b
  have q : ∀ r ⊆ t a b, ∀ k, C.Count r (K ⊓ a.ker ⊓ b.ker) k →
      LocalValue V G (fun i => Active.cut b (L i)) r w χ (z k) := by
    intro r hr k ck
    refine h k (fs.sub hr) ?_ hw
    rintro _ h'
    cases h'
    exact ⟨g,C,_,uc.sub hr,ck,vs.sub hr⟩
  refine le_trans ?_ ((aggregate uc vs g hw q).trans ?_)
  · exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [eq i hi]; rfl)
  refine mean_le fun r => cost_mono V G w ?_
  intro i hi
  obtain ⟨hi,hr⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1,(kept.mp hi).2.2,hr⟩

end Shannon.Layer.Active
