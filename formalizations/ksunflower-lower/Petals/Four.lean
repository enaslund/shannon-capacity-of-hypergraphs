module

public import Petals.Regular
public import Petals.Mark

/-!
# The four-petal bound

Place one long regular code across all unprescribed positions, with a
single padding loss for the entire word. In each group of 40 bits this
gives the weight R⁴ + 108 R².
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Four
open Finset

variable {N : ℕ}

abbrev Free (s : Fin N → Status) :=
  {p : Fin N × Fin 4 // fixed (s p.1) p.2 = none}

def fill (s : Fin N → Status) (w : Free s → Mask 10) (p : Fin N × Fin 4) : Mask 10 :=
  if h : fixed (s p.1) p.2 = none then w ⟨p,h⟩ else (fixed (s p.1) p.2).getD ∅

lemma allows_fill (s : Fin N → Status) (C : Regular (Free s)) (i : C.Id) (p : Fin N × Fin 4) :
    Allows (s p.1) p.2 (fill s (C.row i) p) := by
  unfold fill Allows
  split
  · next h => rw [dite_eq_left h]; exact C.sizes _ _
  · next w h => simp [h]

private lemma group_count (s : Status) :
    (univ.filter fun j => fixed s j = none).card = if s = none then 4 else 2 := by
  revert s
  decide +kernel

lemma sum_status (N : ℕ) (R : ℝ) :
    (∑ s : Fin N → Status, R ^ Fintype.card (Free s)) = (R^4 + 108*R^2)^N := by
  let f (s : Status) := R ^ (if s = none then 4 else 2 : ℕ)
  have eq (s : Fin N → Status) : R ^ Fintype.card (Free s) = ∏ i, f (s i) := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, ← Finset.prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => by
      rw [← card_filter]
      exact congrArg (R ^ ·) (group_count (s i))
  have h : ∑ x, f x = R^4+108*R^2 := by
    rw [Fintype.sum_option]
    simp [f, Pair]
  simp_rw [eq]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Status) => f x)]
  simp [h]

lemma many_groups (hN : 0 < N) (C : ∀ s : Fin N → Status, Regular (Free s)) :
    (∑ s, (C s).count) ≤ (thetaSF 4 ^ 40)^N := by
  classical
  let I := Σ s, (C s).Id
  let z (i : I) := fill i.1 ((C i.1).row i.2)
  have hcode (x : Fin 4 → I) (hw : ∀ p, Mask.Weak fun i => z (x i) p) : ∀ i l, x i = x l := by
    have h (i l) : (x i).1 = (x l).1 := funext fun j =>
      status_code (fun i => (x i).1 j) (fun i q => z (x i) (j,q))
        (fun i q => allows_fill _ _ _ (j,q)) (fun q => hw (j,q)) i l
    obtain ⟨s,y,rfl⟩ := same_fiber 0 x h
    have he := (C s).code y (by
      rintro ⟨p,hp⟩
      simpa only [z,fill,dite_eq_left hp] using hw p)
    intro i l
    simp [he i l]
  have hb := index_bound (α := (Fin N × Fin 4) × Fin 10) (ι := I)
    (by simp [hN]) (by decide : 2 ≤ 4) (fun i p => Mask.bit (z i p.1) p.2)
    (fun x h => hcode x fun p j => h (p,j))
  rw [← pow_mul, Nat.mul_comm 40 N, show 40 = 4*10 by rfl, ← Nat.mul_assoc]
  simpa [I, Fintype.card_sigma, Regular.count] using hb

lemma rate {R : ℝ} (hR : 1 ≤ R) (ha : (R+71)/116 < capacity (Ak 2)) :
    R^4 + 108*R^2 ≤ thetaSF 4 ^ 40 := by
  obtain ⟨c,hc,h⟩ := regular_rate hR ha
  apply exponential_le (C := c⁻¹) (pow_nonneg (theta_pos _).le _) (by positivity)
  intro N hN
  choose C hC using fun s : Fin N → Status => h (Free s)
  rw [← sum_status, le_inv_mul_iff₀ hc,mul_sum]
  exact (sum_le_sum fun s _ => hC s).trans (many_groups hN C)

theorem lower (ha : 1.929389206059749833994664655182 < capacity (Ak 2)) :
    1.65372 < thetaSF 4 := by
  have h := rate (R := 152.8) (by norm_num) (lt_trans (by norm_num) ha)
  by_contra! e
  have := h.trans (pow_le_pow_left₀ (theta_pos 4).le e 40)
  norm_num at this

end Shannon.Petals.Four
