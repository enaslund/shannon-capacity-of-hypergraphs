module

public import Shannon.Fixed.Priority

@[expose] public section

/-! # Three families of exceptional positions

For each label u we have a row set and a column set. The middle
positions are shared by all labels. The three parts of a test use
the same row and column label t and the middle label u.
-/

namespace Shannon.Dyad
open Finset
noncomputable section

structure Partition (B : Type) (m n : ℕ) where
  rows : B → Finset (Index B m n)
  cols : B → Finset (Index B m n)
  mid : Finset (Index B m n)
  X : B → Index B m n → Space (m*2) n
  Y : B → Index B m n → Space (m*2) n
  Z : Index B m n → Space (m*2) n
  target : ∀ u t (e : Sample m n),
    X u (t,read Triple.a e) + Y u (t,read Triple.b e) + Z (u,read Triple.c e) = -1
  match_labels : ∀ u x y z, x ∈ rows u → y ∈ cols u → z ∈ mid →
    X u x + Y u y + Z z = -1 →
    x.1 = y.1 ∧ z.1 = u ∧ ∀ i, m-1 ≤ (x.2 i).val+(y.2 i).val+(z.2 i).val

variable {m n : ℕ} {B : Type} [Fintype B] [DecidableEq B]

namespace Partition
variable (D : Partition B m n) (P : Peak m) (Q : Peak (m*2))

def keeps (u t : B) (e : Sample m n) :=
  (t,read Triple.a e) ∈ D.rows u ∧ (t,read Triple.b e) ∈ D.cols u ∧
    (u,read Triple.c e) ∈ D.mid

instance (u t : B) (e : Sample m n) : Decidable (D.keeps u t e) := by
  unfold keeps; infer_instance

theorem cover [NeZero (m*2)] (hq : ∃ h : ℕ, m*2 = 2^h) :
    ∃ (S T : B → Finset (Index B m n)) (U : Finset (Index B m n)),
      (∀ u, (S u).card ≤ (Q.low n).card) ∧ (∀ u, (T u).card ≤ (Q.low n).card) ∧
      U.card ≤ (Q.low n).card ∧
      ∀ u t e, D.keeps u t e →
        (t,read Triple.a e) ∈ S u ∨ (t,read Triple.b e) ∈ T u ∨ (u,read Triple.c e) ∈ U := by
  choose S hs gs using fun u => pivots (tests Q (D.X u)) front (D.rows u)
  choose T ht gt using fun u => pivots (tests Q (D.Y u)) back (D.cols u)
  obtain ⟨U,hu,gu⟩ := pivots (tests Q D.Z) front D.mid
  simp only [Fintype.card_coe] at hs ht hu
  refine ⟨S,T,U,hs,ht,hu,?_⟩
  rintro u t e ⟨ha,hb,hc⟩
  by_contra! h
  refine exclude hq (gs _ _ ha h.1) (gt _ _ hb h.2.1) (gu _ hc h.2.2) (D.target u t e) ?_
  intro x y z hx hy hz eq
  obtain ⟨he,hf,hg⟩ := D.match_labels u x y z hx.1 hy.1 hz.1 eq
  exact first_only hx.2 hy.2 hz.2 he hf (fun l => (draw (e l)).total.le.trans (hg l))

def hits (S : Finset (Index B m n)) (f : Triple m → Fin m) (t : B) (w : Sample m n) :=
  if (t,read f w) ∈ S then mass P.chance w else 0

def accepted (u t : B) (w : Sample m n) := if D.keeps u t w then mass P.chance w else 0

theorem rare [NeZero (m*2)] (hq : ∃ h : ℕ, m*2 = 2^h) (hb : Fintype.card B = 2^n)
    {β : ℝ} (bound : ∀ S : Finset (Index B m n), S.card ≤ (Q.low n).card →
      ∑ x ∈ S, mass P.p x.2 ≤ (2:ℝ)^n * (2*β^n)) :
    ∑ u, ∑ t, ∑ w, D.accepted P u t w ≤ (2:ℝ)^n * 2^n * (6*β^n) := by
  obtain ⟨S,T,U,hs,ht,hu,h⟩ := D.cover Q hq
  have h₁ (R : Finset (Index B m n)) (hr : R.card ≤ (Q.low n).card)
      {f} (hf : Peak.Position f) :
      ∑ t, ∑ w, hits P R f t w ≤ (2:ℝ)^n * (2*β^n) :=
    (P.sample_hit hf R).trans_le (bound R hr)
  have h₂ (R : B → Finset (Index B m n)) (hr : ∀ u, (R u).card ≤ (Q.low n).card)
      {f} (hf : Peak.Position f) :
      ∑ u, ∑ t, ∑ w, hits P (R u) f t w ≤ (2:ℝ)^n * (2^n * (2*β^n)) := by
    simpa only [sum_const,card_univ,hb,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (sum_le_sum (s := univ) fun u _ => h₁ (R u) (hr u) hf)
  have a := h₂ S hs (f := Triple.a) (.inl rfl)
  have b := h₂ T ht (f := Triple.b) (.inr (.inl rfl))
  have c : ∑ u, ∑ _ : B, ∑ w, hits P U Triple.c u w ≤ (2:ℝ)^n * (2^n * (2*β^n)) := by
    rw [sum_comm]
    exact h₂ (fun _ => U) (fun _ => hu) (.inr (.inr rfl))
  have hv (u t : B) (w : Sample m n) :
      D.accepted P u t w ≤ hits P (S u) Triple.a t w + hits P (T u) Triple.b t w +
        hits P U Triple.c u w := by
    have hw : 0 ≤ mass P.chance w := prod_nonneg fun _ _ => P.chance_nonneg _
    have := h u t w
    unfold accepted hits
    split_ifs <;> first | linarith | tauto
  have hh := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun t _ =>
    sum_le_sum (s := univ) fun w _ => hv u t w
  simp only [sum_add_distrib] at hh
  linarith

end Partition
end
end Shannon.Dyad
