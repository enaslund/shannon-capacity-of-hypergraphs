module

public import Shannon.ShortPoints

@[expose] public section

/-!
# A shorter point problem on the low arm

A high row preserves all the outside axes. The low arm at rank one
first misses the upper, then cuts the lower, hence gets a full round
of thinning before it enters the point recurrence.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E β : Type} [AddCommGroup E] [Module F E] {G : Model β}
  {L : β → Flag E} {s t : Finset β} {K : Space E} {a : Form E} {d n : ℕ}
  {o : Option ℕ} {w : β → ℝ} {V : Global cap} {z : ℕ → ℝ}

def Scope (o : Option ℕ) (G : Model β) (L : β → Flag E) (s : Finset β) : Prop :=
  ∀ n, o = some n → Symm G ∧ ∃ (C : Chart E β) (K : Space E), C.Fits G L s K ∧ C.Count s K n ∧ Chart.Distinct G L s

lemma Scope.all (G : Model β) (L : β → Flag E) (s : Finset β) : Scope none G L s :=
  fun _ e => by contradiction

lemma Scope.sub (h : Scope o G L s) (ht : t ⊆ s) : Scope o G L t := by
  intro n e
  obtain ⟨g,C,K,f,c,v⟩ := h n e
  exact ⟨g,C,K,f.sub ht,c.sub ht,v.sub ht⟩

variable [Finite E] {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop} {v u : ℝ}

lemma Scope.front (h : Scope o G L s) (f : System d G L s) (a : Form E)
    (ht : t ⊆ s) (ha : ∀ ⦃i⦄, i ∈ t → hit a (L i).1) :
    Scope o G (fun i => Active.cut a (L i)) t := by
  intro n e
  obtain ⟨g,C,K,p,c,v⟩ := h n e
  refine ⟨g,C,K ⊓ a.ker,(p.sub ht).cut a,?_,v.front f a ht ha⟩
  intro i hi
  rw [p.hit_eq (ht hi) ((ha hi).mono (f.dims (ht hi)).1),c (ht hi)]

def ScopedValue (o : Option ℕ) (V : Global cap) (d : ℕ) (χ : γ → Space E → Prop) (v : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System d G L s → Scope o G L s → (∀ i, 0 ≤ w i) → LocalValue V G L s w χ v

def LowValue (o : Option ℕ) (V : Global cap) (d : ℕ) (χ : γ → Space E → Prop) (v : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System (d+1) G L s → Scope o G L s → (∀ i, 0 ≤ w i) →
    ((1/2^(d+1))/2)*(1-1/2^(d+1))*v*(∑ i ∈ s, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, cost V G w (keep L s (Low a b (χ c)))

omit [Nonempty γ] in
lemma Valued.restrict (h : Valued V d χ v) (o : Option ℕ) : ScopedValue o V d χ v :=
  fun _ _ _ _ _ f _ hw => h f hw

omit [Nonempty γ] in
lemma ScopedValue.univ (h : ScopedValue none V d χ v) : Valued V d χ v :=
  fun _ _ _ _ _ f hw => h f (Scope.all _ _ _) hw

omit [Nonempty γ] in
lemma ScopedValue.weaken (h : ScopedValue o V d χ v) (e : u ≤ v) : ScopedValue o V d χ u := by
  intro β G L s w f p hw
  exact (mul_le_mul_of_nonneg_right e (Finset.sum_nonneg fun _ _ => hw _)).trans (h f p hw)

omit [Nonempty γ] in
lemma ScopedValue.low (h : ScopedValue o V d χ v) : LowValue o V d χ v := by
  intro β G L s w f p hw
  refine low_average_of f fun a b => h (f.after_cut b (subset _ _ _)
    (fun _ hi => (kept.mp hi).2.2)) (p.front f b (subset _ _ _) (fun _ hi => (kept.mp hi).2.2)) hw

lemma ScopedValue.arm (h : ScopedValue (E := E) o V d hit u) (b : ScopedValue o V d χ v)
    (f : System (d+1) G L s) (p : Scope o G L s) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i) * ((1-1/2^(d+1))*(u+(1/2^(d+1))*v/2)) ≤
      𝔼 a, 𝔼 b, 𝔼 c, armPrice V G w L s a b (χ c) := by
  simp_rw [armPrice,Finset.expect_add_distrib,Fintype.expect_const]
  refine le_trans (by ring_nf; exact le_rfl)
    (add_le_add (high_average_of f (g := u) (V := V) (w := w) ?_) (b.low f p hw))
  exact fun a => h (f.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2))
    (p.front f a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw

abbrev Entry (E : Type) [AddCommGroup E] [Module F E] [Finite E] (o : Option ℕ)
    (V : Global cap) (q : ℝ) := LowValue (E := E) (γ := Unit) o V 0 (fun _ _ => True) q

theorem shortened (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (hz : ∀ r ≤ n, den r * z r ≤ S V 1 (bin r (Chart.less z r))/2) :
    Entry E (some n) V (bin n z) := by
  intro β G L s w f p hw
  obtain ⟨g,C,K,h,c,_⟩ := p n rfl
  let t (a b : Form E) := keep L s (fun X => ¬hit a X.2 ∧ hit b X.1)
  let W (a : Form E) (i : β) := z (C.countAfter K a i) * w i
  have avg (a : Form E) :
      (𝔼 b, ∑ i ∈ t a b, W a i) = 1/2 * (∑ i ∈ keep L s (missed a), W a i) := by
    have eq (b : Form E) : t a b = keep L (keep L s (missed a)) (front b) := by
      ext i; simp only [t,kept,front,missed,and_assoc]
    simp_rw [eq]
    apply mass_mean (W a) L _ front
    intro i hi
    unfold front; rw [prob_hit (f.dims (kept.mp hi).1).2.1]; norm_num
  have av : (𝔼 a, ∑ i ∈ keep L s (missed a), W a i) = 1/4 * bin n z * (∑ i ∈ s, w i) := by
    simp only [keep,Finset.sum_filter]
    rw [Finset.expect_sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := h.thin hi z
    rw [c hi,prob_miss (f.dims hi).2.2] at e
    norm_num at e
    rw [← e,Finset.expect_mul]
    exact mean_eq fun a => by by_cases p : hit a (L i).2 <;> simp [missed,ind,p,Chart.countAfter,W]
  refine le_trans (b := 𝔼 a, 𝔼 b, ∑ i ∈ t a b, W a i)
    (by simp_rw [avg,← Finset.mul_expect,av]; exact le_of_eq (by ring)) ?_
  refine mean_le fun a => mean_le fun b => ?_
  simp only [Fintype.expect_const]
  have sub : t a b ⊆ s := subset _ _ _
  have hit' : ∀ ⦃i⦄, i ∈ t a b → hit b (L i).1 := fun _ hi => (kept.mp hi).2.2
  have u := (h.sub sub).miss (a := a) (fun _ hi => (kept.mp hi).2.1)
  have eq (i) (hi : i ∈ t a b) : C.outside (K ⊓ a.ker ⊓ b.ker) i =
      C.outside (K ⊓ a.ker) i := u.hit_eq hi ((hit' hi).mono (f.dims (sub hi)).1)
  have fs := f.after_cut b sub hit'
  have uc := u.cut b
  have cost' : cost V G w (t a b) ≤ cost V G w (keep L s (Low a b fun _ => True)) := by
    refine cost_mono V G w fun i hi => ?_
    exact kept.mpr ⟨sub hi,(kept.mp hi).2.1,hit' hi,trivial⟩
  refine le_trans ?_ cost'
  refine le_trans ?_ (uc.priced fs g hw (z := z) ?_)
  · exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [eq i hi]; rfl)
  intro r hr k ck
  rcases r.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · rw [Finset.sum_empty,mul_zero]; exact cost_nonneg _ _ _ _
  have kn : k ≤ n := by
    rw [← ck hi,eq i (hr hi),← c (sub (hr hi))]
    exact Finset.card_le_card (C.outside_sub K _ i)
  exact (uc.sub hr).points (fs.sub hr) g hw ck (fun j hj => hz j (hj.trans kn))

end Shannon.Layer.Active
