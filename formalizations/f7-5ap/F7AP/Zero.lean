module

public import F7AP.Address
public import F7AP.Scalar

/-!
# Counting the zero-scalar letters

The labels of block i are (pᵢ, vᵢ, yᵢ, sᵢ), with pᵢ the difference
from an auxiliary u and yᵢ the difference from an auxiliary address.
Choose a single index where yᵢ hits the address and vᵢ is active.
The 48² choices at that index guarantee eligibility. Choosing the
index as a function of the labels avoids counting a word twice.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Zero
open Address
variable {k : ℕ}

def Hit (a : P) (b : B) := active b.2.1 ∧ b.2.2.1 = a
def Ready (a : P) (w : Fin k → B) := ∃ i, Hit a (w i)

instance (a : P) (b : B) : Decidable (Hit a b) := by unfold Hit; infer_instance
instance (a : P) (w : Fin k → B) : Decidable (Ready a w) := by unfold Ready; infer_instance

abbrev Pair := {p : P // p ≠ 0} × {p : P // p ≠ 0}
abbrev Choice (a : P) (k : ℕ) := {w : Fin k → B // Ready a w}
abbrev Context (k : ℕ) := Σ a : Addr, Choice a.val k
abbrev Letter (k : ℕ) := Context k × Pair

set_option synthInstance.maxSize 512 in
instance (k : ℕ) : Fintype (Context k) := inferInstance

private def hitEquiv (a : P) : {b : B // Hit a b} ≃ U × {v : T // active v} × K where
  toFun b := (b.val.1, ⟨b.val.2.1, b.property.1⟩, b.val.2.2.2)
  invFun p := ⟨(p.1, p.2.1.val, a, p.2.2), p.2.1.property, rfl⟩
  left_inv b := Subtype.ext (by simp only [← b.property.2])
  right_inv _ := rfl

private def missEquiv (a : P) (k : ℕ) :
    {w : Fin k → B // ¬ Ready a w} ≃ (Fin k → {b : B // ¬ Hit a b}) where
  toFun w i := ⟨w.val i, fun h => w.property ⟨i, h⟩⟩
  invFun w := ⟨fun i => (w i).val, fun ⟨i, h⟩ => (w i).property h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem active_count : Fintype.card {v : T // active v} = 171 := by decide +kernel

private theorem miss_count (a : P) :
    Fintype.card {b : B // ¬ Hit a b} = 7^5 * 16636 := by
  rw [Fintype.card_subtype_compl, Fintype.card_congr (hitEquiv a)]
  simp only [Fintype.card_prod, active_count]
  norm_num [K, ZMod.card]

theorem choices (a : P) (k : ℕ) :
    Fintype.card (Choice a k) = (7^10)^k - (7^5 * 16636)^k := by
  have h := Fintype.card_congr (missEquiv a k)
  rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, miss_count] at h
  have hb : Fintype.card B = 7^10 := by simp [B, U, T, P, K, ZMod.card]
  have hle := Fintype.card_subtype_le (Ready (k := k) a)
  rw [Fintype.card_fun, Fintype.card_fin, hb] at hle
  rw [hb] at h
  unfold Choice
  omega

theorem count (k : ℕ) :
    Fintype.card (Letter k) = 10 * 2304 * ((7^10)^k - (7^5 * 16636)^k) := by
  have hp : Fintype.card Pair = 2304 := by
    rw [Fintype.card_prod]
    have h : Fintype.card {p : P // p ≠ 0} = 48 := by decide +kernel
    rw [h]
  rw [Fintype.card_prod, Fintype.card_sigma, hp]
  simp only [choices, Finset.sum_const, Finset.card_univ, Address.count, smul_eq_mul]
  ring

def pick (c : Context k) := Classical.choose c.2.property

def address (z : Letter k) : P := z.1.1.val
def labels (z : Letter k) := z.1.2.val
def base (z : Letter k) : U :=
  (z.2.1.val, z.2.2.val) - (labels z (pick z.1)).1

theorem equal {z t : Letter k} (ha : address z = address t) (hl : labels z = labels t)
    (hb : base z = base t) : z = t := by
  obtain ⟨⟨a, w⟩, p⟩ := z
  obtain ⟨⟨b, v⟩, r⟩ := t
  have : a = b := Subtype.ext ha
  subst b
  have : w = v := Subtype.ext hl
  subst v
  have e : (p.1.val, p.2.val) = (r.1.val, r.2.val) := sub_left_inj.mp hb
  exact Prod.ext rfl (Prod.ext (Subtype.ext (congrArg Prod.fst e))
    (Subtype.ext (congrArg Prod.snd e)))

/-- Reconstruct the w coordinate from u and its address. -/
def solve (u : U) (a : P) := -J (Q u - a)

@[simp] theorem g_solve (u : U) (a : P) : g u (solve u a) = a := by
  rw [g, solve, J_inv, sub_sub_cancel]

def block (z : Letter k) (i : Fin k) : B :=
  let l := labels z i
  let u := base z + l.1
  (u, l.2.1, solve u (address z - l.2.2.1), l.2.2.2)

def extra (z : Letter k) : Extra := (base z, solve (base z) (address z))

def output (z : Letter k) := (block z, extra z)

theorem eligible (z : Letter k) : ∃ i, Eligible (block z i) := by
  let i := pick z.1
  have hit : Hit (address z) (labels z i) := Classical.choose_spec z.1.2.property
  have hu : (block z i).1 = (z.2.1.val, z.2.2.val) := sub_add_cancel _ _
  refine ⟨i, ?_, ?_, ?_, hit.1⟩
  · simp [block, hit.2]
  · rw [hu]; exact z.2.1.property
  · rw [hu]; exact z.2.2.property

end Shannon.Five.Zero
