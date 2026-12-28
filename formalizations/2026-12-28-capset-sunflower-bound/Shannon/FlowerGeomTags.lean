module

public import Shannon.FlowerGeomCube

@[expose] public section

/-!
# Up to three extra binary positions, at bits six through eight
-/

noncomputable section
namespace Shannon.Flower.Mask
open Tensor Target

def tags (t w v : ℝ) (k : ℕ) :=
  if k=6 then t else if k=7 then w else if k=8 then v else 1

def tagged (t w v : ℝ) (x : ℕ) :=
  (if x.testBit 6 then t else 1) * (if x.testBit 7 then w else 1) *
  (if x.testBit 8 then v else 1)

variable {T : Graph} (V : Global T) {t w v : ℝ} {a : ℝ} {l : List ℕ}

lemma pos_tags (ht : 0 < t) (hw : 0 < w) (hv : 0 < v) (i) : 0 < tags t w v i := by
  unfold tags
  split_ifs <;> positivity

lemma pos_tagged (ht : 0 < t) (hw : 0 < w) (hv : 0 < v) (i) : 0 < tagged t w v i := by
  unfold tagged
  split_ifs <;> positivity

lemma small_tags {i : ℕ} (hi : i < 6) : tags t w v i = 1 := by
  unfold tags
  split_ifs <;> first | rfl | omega

lemma digit_start (x : ℕ) : digits (tags t w v) 0 6 x = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  simp [small_tags (Finset.mem_Ico.mp hi).2]

lemma cost_start : cost V (tags t w v) 0 6 = S V 1 1 ^ 6 := by
  have he : cost V (tags t w v) 0 6 = ∏ _i ∈ Finset.Ico 0 6, S V 1 1 :=
    Finset.prod_congr rfl fun i hi => by rw [small_tags (Finset.mem_Ico.mp hi).2]
  simp [he]

lemma digit_succ {m n : ℕ} (h : m ≤ n) (x) :
    digits (tags t w v) m (n+1) x = digits (tags t w v) m n x *
      (if x.testBit n then tags t w v n else 1) :=
  Finset.prod_Ico_succ_top h _

lemma cost_succ {m n : ℕ} (h : m ≤ n) :
    cost V (tags t w v) m (n+1) = cost V (tags t w v) m n * S V (tags t w v n) 1 :=
  Finset.prod_Ico_succ_top h _

lemma Pay.seven {V : Global T} (h : Pay V (tagged t 1 1) l a) (ht : 0 < t)
    (hl : ∀ x ∈ l, x < 128) : a ≤ S V 1 1 ^ 6 * S V t 1 := by
  have e := h.cube 7 (tags t 1 1) (pos_tags ht one_pos one_pos) hl (by
    intro x _
    rw [digit_succ (n := 6) (by decide),digit_start]
    simp [tagged,tags])
  rw [cost_succ V (n := 6) (by decide),cost_start] at e
  exact e

lemma Pay.eight {V : Global T} (h : Pay V (tagged t w 1) l a) (ht : 0 < t) (hw : 0 < w)
    (hl : ∀ x ∈ l, x < 256) : a ≤ S V 1 1 ^ 6 * S V t 1 * S V w 1 := by
  have e := h.cube 8 (tags t w 1) (pos_tags ht hw one_pos) hl (by
    intro x _
    rw [digit_succ (n := 7) (by decide),digit_succ (n := 6) (by decide),digit_start]
    simp [tagged,tags])
  rw [cost_succ V (n := 7) (by decide),cost_succ V (n := 6) (by decide),cost_start] at e
  exact e

end Shannon.Flower.Mask
