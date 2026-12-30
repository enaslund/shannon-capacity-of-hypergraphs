module

public import Shannon.ParityDelete
public import Shannon.ParityTransfer

@[expose] public section

/-!
# Interleaving a puncture with ordinary pivots

Record the marked positions explicitly. At each finite approximation
these are unit trits, so adding one at those positions preserves
weights. No ordered position in a limiting block is ever marked.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Filter
open scoped Topology

structure Marked (D : Board) (J L : Mask) : Prop where
  inc : L ⊆ J
  unit : ∀ i ∈ L, (D i).trit ∧ (D i).weight = 1

/-- Limiting analogue of a price with one word removed. -/
structure Hole {T} (V : Global T) (D : Board) (w : ℕ) (B : Block)
    (J L : Mask) (k : Digit) (l : ℕ) (a : ℝ) : Prop where
  marked : Marked D J L
  size : L.card = k.val
  pos : 0 < a
  limit : ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (a / B.q^l)) ∧
    ∀ᶠ n in atTop, Deleted V (pad w D (B.ratio V n)) (span w J (l*n)) L k (f n)

variable {T : Graph} {V : Global T} {D : Board} {J L : Mask} {w j l : ℕ}
  {B : Block} {a b d c : ℝ} {f g : ℕ → ℝ}

lemma scaled_S (hc : 0 < c) (hf : Tendsto f atTop (𝓝 (a/c)))
    (hg : Tendsto g atTop (𝓝 (b/c))) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => S V (f n) (g n)) atTop (𝓝 (S V a b / c)) := by
  rw [show S V a b / c = S V (a/c) (b/c) by
    rw [S,S,div_eq_inv_mul,← ordered.scale V _ (inv_nonneg.mpr hc.le)]
    congr 1
    funext i
    fin_cases i <;> simp [div_eq_inv_mul]]
  apply ordered.tendsto_price
  · filter_upwards [hf.eventually (lt_mem_nhds (div_pos ha hc)),
      hg.eventually (lt_mem_nhds (div_pos hb hc))] with n hn hm i
    fin_cases i
    · exact le_of_lt hn
    · exact le_of_lt hm
  · intro i
    fin_cases i
    · exact hf
    · exact hg

lemma scaled_line {h : ℕ → ℝ} (hc : 0 < c) (hf : Tendsto f atTop (𝓝 (a/c)))
    (hg : Tendsto g atTop (𝓝 (b/c))) (hh : Tendsto h atTop (𝓝 (d/c)))
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    Tendsto (fun n => K V (f n) (g n) (h n)) atTop (𝓝 (K V a b d / c)) := by
  rw [div_eq_inv_mul,← Axial.Trit.scale _ (inv_nonneg.mpr hc.le),
    ← div_eq_inv_mul,← div_eq_inv_mul,← div_eq_inv_mul]
  apply ternary.tendsto_price
  · filter_upwards [hf.eventually (lt_mem_nhds (div_pos ha hc)),
      hg.eventually (lt_mem_nhds (div_pos hb hc)),
      hh.eventually (lt_mem_nhds (div_pos hd hc))] with n hn hm hk i
    fin_cases i
    · exact le_of_lt hn
    · exact le_of_lt hm
    · exact le_of_lt hk
  · intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hh

lemma scaled_K (hc : 0 < c) (hf : Tendsto f atTop (𝓝 (a/c)))
    (hg : Tendsto g atTop (𝓝 (b/c))) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => K V (f n) (f n) (g n)) atTop (𝓝 (K V a a b / c)) := scaled_line hc hf hf hg ha ha hb

lemma scaled_mul (x : ℝ) (hf : Tendsto f atTop (𝓝 (a/c))) :
    Tendsto (fun n => x*f n) atTop (𝓝 (x*a/c)) := by
  rw [mul_div_assoc]
  exact hf.const_mul _

lemma scaled_add (x : ℝ) (hc : 0 < c) (hf : Tendsto f atTop (𝓝 (a/c))) :
    Tendsto (fun n => f n+x) atTop (𝓝 ((a+x*c)/c)) := by
  rw [add_div,mul_div_cancel_right₀ _ hc.ne']
  exact hf.add_const _

private lemma fresh (hj : j ∉ J) (hw : j < w) (n : ℕ) : j ∉ span w J n := by
  simp [span,hj,not_le.mpr hw]

private lemma extend (w n j : ℕ) (J : Mask) :
    span w (insert j J) n = insert j (span w J n) := by
  simp only [span,Finset.insert_union]

namespace Hole

theorem first (hj : j ∉ J) (hw : j < w) (ht : (D j).trit) (hu : (D j).weight = 1)
    (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Hole V D w B (insert j J) {j} 1 l (S V ((D j).total*b) (a+(D j).weight*B.q^l)) := by
  obtain ⟨f,hf,F⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  have hc := pow_pos B.pos l
  have ha := add_pos X.pos (mul_pos (D j).pos hc)
  refine ⟨⟨by simp,by simp [ht,hu]⟩,by simp,ha.trans_le (ordered.lower V ![_,_] 1),_,
    scaled_S hc (scaled_mul _ hg) (scaled_add _ hc hf) (mul_pos (D j).positive Y.pos) ha,?_⟩
  filter_upwards [F,G] with n hn hm
  have h : pad w D (B.ratio V n) j = D j := ite_eq_left hw
  rw [extend]
  simpa only [h] using delete_first (fresh hj hw _) (by rwa [h]) hn hm

lemma keep (h : Marked D J L) (j : ℕ) : Marked D (insert j J) L :=
  ⟨h.inc.trans (Finset.subset_insert _ _),h.unit⟩

theorem odd (hj : j ∉ J) (hw : j < w)
    (Z : Hole V D w B J L 1 l d) (Y : Claim V D w B J 2 l b) :
    Hole V D w B (insert j J) L 1 l (S V ((D j).total*b) (d+(D j).total*B.q^l)) := by
  obtain ⟨f,hf,F⟩ := Z.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  have hc := pow_pos B.pos l
  have ha := add_pos Z.pos (mul_pos (D j).positive hc)
  refine ⟨keep Z.marked j,Z.size,ha.trans_le (ordered.lower V ![_,_] 1),_,
    scaled_S hc (scaled_mul _ hg) (scaled_add _ hc hf) (mul_pos (D j).positive Y.pos) ha,?_⟩
  filter_upwards [F,G] with n hn hm
  have h : pad w D (B.ratio V n) j = D j := ite_eq_left hw
  rw [extend]
  simpa only [h] using delete_odd (fresh hj hw _) (fun e => hj (Z.marked.inc e)) hn hm

theorem even (hj : j ∉ J) (hw : j < w)
    (X : Claim V D w B J 1 l a) (Z : Hole V D w B J L 2 l d) :
    Hole V D w B (insert j J) L 2 l (S V ((D j).total*a) d) := by
  obtain ⟨f,hf,F⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Z.limit
  refine ⟨keep Z.marked j,Z.size,Z.pos.trans_le (ordered.lower V ![_,_] 1),_,
    scaled_S (pow_pos B.pos l) (scaled_mul _ hf) hg (mul_pos (D j).positive X.pos) Z.pos,?_⟩
  filter_upwards [F,G] with n hn hm
  have h : pad w D (B.ratio V n) j = D j := ite_eq_left hw
  rw [extend]
  simpa only [h] using delete_even (fresh hj hw _) (fun e => hj (Z.marked.inc e)) hn hm

theorem trit (hj : j ∉ J) (hw : j < w) (ht : (D j).trit)
    (X : Claim V D w B J 1 l a) (Z : Hole V D w B J L 2 l d) :
    Hole V D w B (insert j J) L 2 l (K V ((D j).weight*a) ((D j).weight*a) d) := by
  obtain ⟨f,hf,F⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Z.limit
  have ha := mul_pos (D j).pos X.pos
  refine ⟨keep Z.marked j,Z.size,Axial.Trit.pos V ha _ _,_,
    scaled_K (pow_pos B.pos l) (scaled_mul _ hf) hg ha Z.pos,?_⟩
  filter_upwards [F,G] with n hn hm
  have h : pad w D (B.ratio V n) j = D j := ite_eq_left hw
  rw [extend]
  simpa only [h] using delete_trit (fresh hj hw _) (fun e => hj (Z.marked.inc e)) (by rwa [h]) hn hm

theorem second (hj : j ∉ J) (hw : j < w) (ht : (D j).trit) (hu : (D j).weight = 1)
    (Z : Hole V D w B J L 1 l d) (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Hole V D w B (insert j J) (insert j L) 2 l (K V ((d+a)/2) ((d+a)/2) b) := by
  obtain ⟨f,hf,F⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  obtain ⟨r,hr,R⟩ := Z.limit
  have hn : j ∉ L := fun e => hj (Z.marked.inc e)
  have ha := div_pos (add_pos Z.pos X.pos) (by norm_num : (0:ℝ) < 2)
  refine ⟨⟨Finset.insert_subset_insert j Z.marked.inc,?_⟩,?_,Axial.Trit.pos V ha _ _,
    fun n => K V ((r n+f n)/2) ((r n+f n)/2) (g n),?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | e
    · exact ⟨ht,hu⟩
    exact Z.marked.unit _ e
  · rw [Finset.card_insert_of_notMem hn,Z.size]
    rfl
  · refine scaled_K (pow_pos B.pos l) ?_ hg ha Y.pos
    rw [div_right_comm,add_div]
    exact (hr.add hf).div_const _
  filter_upwards [F,G,R] with n hx hy hz
  have h : pad w D (B.ratio V n) j = D j := ite_eq_left hw
  rw [extend]
  exact delete_second (fresh hj hw _) hn (by rwa [h]) (by rwa [h]) hz hx hy

end Hole
end Shannon.Parity
