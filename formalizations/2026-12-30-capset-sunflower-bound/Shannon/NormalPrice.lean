module

public import Shannon.NormalFlat

@[expose] public section

/-!
# Combining full and flat projections

Full projections are priced through the nonzero binary points. Their
common expected fiber weight is bounded before the point price is
applied. The ordered split then preserves the entire flat payment.
-/

noncomputable section
namespace Shannon.Layer.Active.Normal
open Tensor Target Flags Projective
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E D β : Type} [AddCommGroup E] [Module F E] [Finite E]
  [AddCommGroup D] [Module F D] [Fintype D] {G : Model β}
  {L : β → Flag E} {s t r : Finset β} {w : β → ℝ} {V : Global cap}
  {X Y Z : Flag E} {d : ℕ} {A : D →ₗ[F] Form E} {p q u : D}

lemma grouped (V : Global cap) (hw : ∀ i, 0 ≤ w i) (f : System d G L s)
    (A : D →ₗ[F] Form E) :
    (block (point D) (nz D)).price V
      (fun p => ∑ i ∈ keep L s (label A p.val), w i) ≤
      cost V G w (keep L s (fun X => full A X.2)) := by
  have hn (p : nz D) := (in_nz D).mp p.property
  apply quotient V G w _ _ (fun p => keep L s (label A p.val)) _ hw
  · intro p i hi
    exact kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1⟩
  · intro p q u i j k hi hj hk h
    obtain ⟨si,x⟩ := kept.mp hi
    obtain ⟨sj,y⟩ := kept.mp hj
    obtain ⟨sk,z⟩ := kept.mp hk
    change (p.val = q.val ∧ q.val = u.val) ∨ p.val + q.val + u.val = 0
    rcases f.edges si sj sk h with ⟨rfl,rfl⟩|e|e
    · exact .inl ⟨unique (f.dims si) (hn p) (hn q) x y,unique (f.dims sj) (hn q) (hn u) y z⟩
    · exact .inr (triangle e (f.dims si) (f.dims sj) (f.dims sk) x y z (hn p) (hn q) (hn u))
    right
    rw [add_right_comm]
    exact triangle e (f.dims si) (f.dims sk) (f.dims sj) x z y (hn p) (hn u) (hn q)
  intro p
  refine (f.sub (subset _ _ _)).free V hw ?_
  intro i j k hi hj hk e
  exact different e (kept.mp hi).2 (kept.mp hj).2 (kept.mp hk).2 (hn p) (hn p) rfl

lemma point_mean (V : Global cap) (hw : ∀ i, 0 ≤ w i) (f : System d G L s)
    (h : Success E D d) :
    (1/2^(d+1)*volume d)*(∑ i ∈ s, w i) * points V (F × D) ≤
      𝔼 A : F × D →ₗ[F] Form E, cost V G w (keep L s (fun X => full A X.2)) := by
  let M := block (point (F × D)) (nz (F × D))
  let W (A : F × D →ₗ[F] Form E) (p : nz (F × D)) :=
    ∑ i ∈ keep L s (label A p.val), w i
  let _ : Nonempty (nz (F × D)) := ⟨⟨(1,0),(in_nz _).mpr (by simp)⟩⟩
  have hw' (A p) : 0 ≤ W A p := Finset.sum_nonneg fun _ _ => hw _
  have hp := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1/2^(d+1)) (volume_pos d).le)
    (Finset.sum_nonneg (s := s) fun i _ => hw i)
  unfold points Projective.value cost
  rw [← Model.scale _ _ _ hp]
  refine le_trans ?_ ((price_mean V M W hw').trans (mean_le fun A => grouped V hw f A))
  refine M.mono V (fun p => mean_nonneg _ (fun _ => hw' _ _)) ?_
  intro p
  simp only [W,keep,Finset.sum_filter,Finset.expect_sum_comm,mul_one,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  refine (mul_le_mul_of_nonneg_right
    (chance h (f.dims hi) ((in_nz _).mp p.property)) (hw i)).trans ?_
  rw [Finset.expect_mul]
  exact le_of_eq (mean_eq fun A => by simp [ind])

def run : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0,z => z
  | n+1,z => evolve (run n z)

variable {z : ℕ → ℝ}

private structure Sample (V : Global cap) (G : Model β) (w : β → ℝ)
    (E : Type) [AddCommGroup E] [Module F E] [Finite E] (d : ℕ) (z : ℕ → ℝ) where
  D : Type
  [group : AddCommGroup D]
  [module : Module F D]
  [finite : Fintype D]
  card : Fintype.card D = 2^d
  ok : Success E D d
  pay : Payment V G w E D (run d z)
  lower : pt V d ≤ points V (F × D)

attribute [local instance] Sample.group Sample.module Sample.finite

private def sample (g : Symm G) (h : ∀ d, Charge V G w E d (z d)) :
    (d : ℕ) → Sample V G w E d z
  | 0 => by
    let Z := Fin 0 → F
    have c : Fintype.card Z = 1 := Fintype.card_unique
    refine ⟨Z,c,?_,empty h,?_⟩
    · intro U _
      have a (A : Z →ₗ[F] Form E) : full A U :=
        fun p hp => (hp (Subsingleton.elim p 0)).elim
      simp [volume,ind,a]
    refine le_trans ?_ (point_step V Z)
    rw [c,Nat.cast_one,pt]
    exact ordered.lower V ![1,points V Z] 0
  | d+1 => by
    let j := sample g h d
    have c : Fintype.card (F × j.D) = 2^(d+1) := by
      rw [Fintype.card_prod,j.card,show Fintype.card F = 2 from ZMod.card 2,pow_succ,Nat.mul_comm]
    refine ⟨F × j.D,c,step j.ok,payment_step g j.pay,?_⟩
    refine le_trans ?_ (point_step V (F × j.D))
    rw [c,Nat.cast_pow,Nat.cast_ofNat,pt]
    have hp := (pt_bounds V d).1.le.trans j.lower
    apply ordered.mono V
    · intro i; fin_cases i; exact (by positivity : (0:ℝ) ≤ 2^(d+1)); exact hp
    intro i; fin_cases i; exact le_rfl; exact j.lower

def improved (V : Global cap) (z : ℕ → ℝ) (d : ℕ) :=
  run (d+1) z d + slope V * (1/2^(d+1)*volume d) * pt V d

theorem project (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ d, Charge V G w E d (z d)) (d : ℕ) :
    Charge V G w E d (improved V z d) := by
  intro L s t f u
  let j := sample g h d
  have c : Fintype.card (F × j.D) = 2^(d+1) := by
    rw [Fintype.card_prod,j.card,show Fintype.card F = 2 from ZMod.card 2,pow_succ,Nat.mul_comm]
  obtain ⟨k,hk,b⟩ := payment_step g j.pay f
  have pay (A : F × j.D →ₗ[F] Form E) :
      cost V G w t + k A + slope V * cost V G w (keep L s (fun X => full A X.2)) ≤
        cost V G w (s ∪ t) := by
    have o := ordered_cost V hw ((subset _ _ _).trans Finset.subset_union_left)
      (Finset.union_subset_union_left (subset _ _ _)) g (apart c g u f A)
    have a := ((endpointLaws V).sun_estimate _ _ (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)).trans o
    exact (add_le_add (b A u) le_rfl).trans a
  have v := mean_le pay
  simp only [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect] at v
  have hp := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1/2^(d+1)) (volume_pos d).le)
    (Finset.sum_nonneg (s := s) fun i _ => hw i)
  have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left j.lower hp).trans
    (point_mean V hw f j.ok)) (slope_nonneg V)
  refine le_trans ?_ ((add_le_add (add_le_add le_rfl hk) a).trans v)
  rw [improved,run]
  exact le_of_eq (by ring)

end Shannon.Layer.Active.Normal
