module

public import Shannon.TwinCut

@[expose] public section

/-!
# One active row and two simultaneous active rows
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g z : ℝ}

variable {P Q : Test E}

def Terminal (k j : ℕ) (V : Global cap) (P Q : Test E) (g z : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m : Finset β⦄ ⦃w : β → ℝ⦄ ⦃n⦄,
    Marked (j+1) G L s m → Scope (some k) G L s → (∀ i, 0 ≤ w i) → 2 < n →
    g * (∑ i ∈ s, w i) ≤ 𝔼 A : Draw E n,
      (cost V G w (keep L s (late P (read A)) ∪ keep L m (late Q (read A))) -
          z * (∑ i ∈ m, w i))

variable {D : ℝ}

structure Plan (k j : ℕ) (V : Global cap) (P Q : Test E) (D z : ℝ) : Prop where
  pos : 0 ≤ D
  last : Terminal k j V P Q (reserve D (j+1)) z
  value : ∀ d, j+1 ≤ d → Flat E k V d (reserve D d)

lemma plan (H : Terminal k j V P Q g z) (hg : 0 ≤ g) :
    Plan k j V P Q ((1-dyad (j+2))*g) z := by
  refine ⟨mul_nonneg (divisor _).le hg,by rwa [reserve_zero],?_⟩
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    rw [reserve_zero]
    intro β G L s w f p hw
    have a : Marked (j+1) G L s ∅ :=
      ⟨f,fun _ _ hi => by simp at hi,fun _ hi => by simp at hi,fun _ _ _ hi => by simp at hi⟩
    have h := H a p hw (by decide : 2 < 3)
    simp only [keep,Finset.filter_empty,Finset.union_empty,Finset.sum_empty,mul_zero,sub_zero] at h
    exact h.trans ((mean_le fun _ => cost_mono V G w (Finset.filter_subset _ _)).trans
      (Fintype.expect_const _).le)
  | succ d _ ih => exact Flat.lift ih

def flagOne (l : ℕ) (A : Rows E) := active (A l)
def markOne (l : ℕ) (A : Rows E) := front (A l)
def flagTwo (A : Rows E) (X : Flag E) := hit (A 0) X.2 ∧ hit (A 1) X.2
def markTwo (A : Rows E) (X : Flag E) := hit (A 0) X.1 ∧ hit (A 1) X.1
def fullTwo (A : Rows E) := Full (A 0 + A 1) (A 0)
def allowed (A : Rows E) (X : Flag E) := hit (A 0) X.1 ∨ hit (A 1) X.1

lemma mean_two (hn : 1 < n) (f : Form E → Form E → ℝ) :
    (𝔼 A : Draw E n, f (read A 0) (read A 1)) = 𝔼 a, 𝔼 b, f a b := by
  obtain _|_|n := n
  · omega
  · omega
  rw [first_row _ (fun A => f (A 0) (A 1))]
  change (𝔼 a, 𝔼 B : Draw E (n+1), f a (read B 0)) = _
  exact mean_eq fun a => by
    rw [first_row _ (fun B => f a (B 0))]
    exact mean_eq fun b => Fintype.expect_const (ι := Draw E n) (f a b)

lemma mean_one (hn : 1 < n) (hl : d ≤ 1) (f : Form E → ℝ) :
    (𝔼 A : Draw E n, f (read A d)) = 𝔼 a, f a := by
  interval_cases d
  · simpa using mean_two (E := E) hn (fun a _ => f a)
  · simpa using mean_two (E := E) hn (fun _ b => f b)

lemma one_chance (E : Type) [AddCommGroup E] [Module F E] [Finite E] (j : ℕ) (hd : d ≤ 1) :
    Chance j (markOne (E := E) d) (1-dyad j) := by
  intro n hn X h
  exact (mean_one hn hd (fun a => ind (hit a X.1))).trans (prob_hit h)

lemma allowed_chance (E : Type) [AddCommGroup E] [Module F E] [Finite E] (j : ℕ) :
    Chance j (allowed (E := E)) (1-(dyad j)^2) := by
  intro n hn X h
  rw [show (𝔼 A : Draw E n, ind (allowed (read A) X)) = 𝔼 a, 𝔼 b, ind (hit a X.1 ∨ hit b X.1)
      from mean_two hn (fun a b => ind (hit a X.1 ∨ hit b X.1))]
  have f (a b : Form E) : ind (hit a X.1 ∨ hit b X.1) =
      1-ind (¬hit a X.1)*ind (¬hit b X.1) := by
    by_cases ha : hit a X.1 <;> by_cases hb : hit b X.1 <;> simp [ind,ha,hb]
  simp_rw [f,Finset.expect_sub_distrib,Fintype.expect_const,← Fintype.expect_mul_expect,prob_miss h]
  rw [dyad,sq]

lemma shear (f : Form E → Form E → ℝ) :
    (𝔼 a, 𝔼 b, f (a+b) a) = 𝔼 a, 𝔼 b, f a b := by
  have e (a : Form E) : (𝔼 b, f (a+b) a) = 𝔼 b, f b a :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  simp_rw [e]
  rw [Finset.expect_comm]

lemma two_chance (E : Type) [AddCommGroup E] [Module F E] [Finite E] (d : ℕ) :
    Chance (d+1) (fullTwo (E := E)) ((1-dyad (d+1))*(1-2*dyad (d+1))) := by
  intro n hn X h
  unfold fullTwo
  rw [mean_two hn (fun a b => ind (Full (a+b) a X)),shear (fun a b => ind (Full a b X))]
  have e (a : Form E) : (𝔼 b, ind (Full a b X)) = ind (hit a X.1) * (1-1/2^d) := by
    by_cases ha : hit a X.1
    · simp only [Full,ind_and,← Finset.mul_expect,prob_hit (rank_cut ha h)]
    · simp [Full,ind,ha]
  simp_rw [e,← Finset.expect_mul,prob_hit h]
  rw [dyad_succ,dyad]
  ring


end Shannon.Layer.Active.Chain.Twin
