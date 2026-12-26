module

public import Shannon.SeedBound

@[expose] public section

/-!
# Alternative splittings on the four-role input

The extra positions are numbered from the low bit. We transport the
checked tables along any injective relabeling of the active positions,
preserving the ordinary label and the marked label. Exchanging the
last two physical roles preserves the four-role relation and the masses.
-/

noncomputable section

namespace Shannon.Schedule
open Tensor (Graph Global)
open Seeds (Entry prepend compatible)
open Seeds.Extra

variable {T : Graph} (V : Global T) (v : ℕ → ℝ) (hv : ∀ j, 0 < v j)
    {a e d : ℝ} (ha : 0 < a) (he : 0 < e) (hd : 0 < d)

namespace Table

def letter (swapH : Bool) (i : Fin 4) := if swapH then exchange i else i

def coord (n : ℕ) (swapH : Bool) (p : ℕ → ℕ) (i : ℕ) : Base.Raw (Fin 4) :=
  (letter swapH (role n i), (zeros n i).image p)

def wt (n : ℕ) (swapH : Bool) (p : ℕ → ℕ) (a e d : ℝ) (i : ℕ) :=
  ((marked a e d).host v).w (coord n swapH p i)

variable {n : ℕ} {swapH mark : Bool} {p : ℕ → ℕ} (hp : Set.InjOn p (Finset.range n))

private lemma start_eq (swapH : Bool) (i : Fin 4) :
    start false (letter swapH i) = start swapH i := by
  cases swapH <;> rfl

private lemma zeros_eq (n i : ℕ) (swapH : Bool) :
    (cell n swapH i).2 = zeros n i := by
  ext j
  simp [cell,Seeds.bit,zeros]

lemma mov {n : ℕ} {p : ℕ → ℕ} (hp : Set.InjOn p (Finset.range n))
    (hn : 0 < n) (i : ℕ) :
    (zeros n i).image p = {p 0} ↔ zeros n i = {0} := by
  refine ⟨?_,fun h => by simp [h]⟩
  intro h
  ext j
  have zero : 0 ∈ zeros n i := by
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (show p 0 ∈ (zeros n i).image p by simp [h])
    rwa [← hp (zeros_sub n i hk) (Finset.mem_range.mpr hn) he]
  rw [Finset.mem_singleton]
  refine ⟨fun hj => hp (zeros_sub n i hj) (Finset.mem_range.mpr hn) ?_,fun h => h ▸ zero⟩
  exact Finset.mem_singleton.mp (h ▸ (Finset.mem_image_of_mem p hj))

include hp in
private lemma place (hn : 0 < n) (i : ℕ) (swapH mark : Bool) :
    Orders.label (if mark then some (p 0) else none)
      ((marked a e d).cell (coord n swapH p i)) = target n swapH mark i := by
  have card : ((zeros n i).image p).card = (zeros n i).card :=
    Finset.card_image_of_injOn (hp.mono (zeros_sub _ _))
  have hcell : (marked a e d).cell (coord n swapH p i) =
      ((cell n swapH i).1, (zeros n i).image p) :=
    Prod.ext (start_eq _ _) rfl
  rw [hcell]
  unfold target Orders.label Orders.ordinary
  have heq : cell n swapH i = (start swapH (role n i),zeros n i) :=
    Prod.ext rfl (zeros_eq _ _ _)
  cases mark <;> simp [Orders.moved,heq,card,mov hp hn i]

include hp in
private lemma read (i : ℕ) (swapH : Bool) (j : Fin n) :
    Orders.digit (p j) ((marked a e d).cell (coord n swapH p i)) = Seeds.bit i j := by
  have h' : p j ∈ (zeros n i).image p ↔ j.val ∈ zeros n i := by
    refine ⟨?_,Finset.mem_image_of_mem p⟩
    intro h
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
    rwa [← hp (zeros_sub _ _ hk) (Finset.mem_range.mpr j.isLt) he]
  simp only [Orders.digit,Base.cell,coord,h']
  exact zeros_bit _ _

include hp in
lemma arm {tree l : Tree} {i : Fin 3} {r : ℝ}
    (hn : 0 < n) (valid : Valid n swapH mark tree)
    (fetch : ∀ x ∈ l, prepend (.A i) x ∈ tree)
    (A : priced V (wt v n swapH p a e d) l r) :
    (marked a e d).Arm v V ((Finset.range n).image p)
      (if mark then some (p 0) else none) (if mark then i else positiveSwap i) r := by
  refine Region.Has.embed A (fun x => coord n swapH p x.1) ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    refine ⟨Finset.image_mono p (zeros_sub n x.1),?_⟩
    rw [place hp hn]
    exact (show (if mark then i else positiveSwap i) = target n swapH mark x.1 from
      valid.supports _ (fetch x hx)).symm
  · intro x y z hx hy hz rel
    apply (Seeds.same (.A i) x y z).mp
    apply valid.projection _ (fetch x hx) _ (fetch y hy) _ (fetch z hz)
    · have H : Seeds.H (letter swapH (role n x.1)) (letter swapH (role n y.1))
          (letter swapH (role n z.1)) := rel.1
      cases swapH
      · exact H
      · exact (exchange_H _ _ _).mpr H
    · intro j
      have H := rel.2 (p j)
      rw [(read (a := a) (e := e) (d := d) hp x.1 swapH j),
        (read hp y.1 swapH j),(read hp z.1 swapH j)] at H
      exact H

lemma mass {p : ℕ → ℕ} (hp : Set.InjOn p (Finset.range n))
    (swapH : Bool) (a e d : ℝ) (i : ℕ) :
    wt v n swapH p a e d i =
    (∏ j ∈ zeros n i, v (p j)) * ![a,e,d,d] (role n i) := by
  have exchange_eq (j : Fin 4) : ![a,e,d,d] (letter swapH j) = ![a,e,d,d] j := by
    cases swapH <;> fin_cases j <;> rfl
  unfold wt Base.host coord marked
  simp only [exchange_eq]
  rw [Finset.prod_image (hp.mono (zeros_sub _ _))]

include hv ha he hd hp in
lemma pos (i : ℕ) : 0 < wt v n swapH p a e d i := by
  rw [mass v hp]
  apply mul_pos (Finset.prod_pos fun _ _ => hv _)
  generalize role n i = j
  fin_cases j <;> assumption

lemma lone {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i : ℕ) :
    priced V w (leaf i) (w i) := by
  simpa [Seeds.row,leaf] using price_row V [i] hw (by simp) (by simp)

lemma two {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i j : ℕ) (hne : i ≠ j) :
    priced V w (sum i j) (w i + w j) := by
  simpa [sum] using price_row V [i,j] hw (by simp) (by simp [hne])

def singleCost (k : ℕ) (a e d : ℝ) (i : ℕ) :=
  let x := ![a,e,d,d] (role 1 i)
  if i.testBit 0 then x else v k*x

def doubleCost (k j : ℕ) (a e d : ℝ) (i : ℕ) :=
  let x := ![a,e,d,d] (role 2 i)
  let y := if i.testBit 1 then x else x*v k
  if i.testBit 0 then y else y*v j

def pairPos (k j n : ℕ) := if n = 0 then j else k

lemma single_inj (k : ℕ) : Set.InjOn (fun _ : ℕ => k) (Finset.range 1) := by
  simp [Set.InjOn]

lemma double_inj {k j : ℕ} (hne : k ≠ j) : Set.InjOn (pairPos k j) (Finset.range 2) := by
  intro x hx y hy he
  simp only [Finset.mem_coe,Finset.mem_range] at hx hy
  interval_cases x <;> interval_cases y <;> simp [pairPos,hne,hne.symm] at he ⊢

lemma single_eq (k : ℕ) (sw : Bool) (a e d : ℝ) :
    wt v 1 sw (fun _ => k) a e d = singleCost v k a e d := by
  funext i
  rw [mass v (single_inj k)]
  unfold zeros singleCost
  rw [Finset.prod_filter,Finset.prod_range_succ]
  cases i.testBit 0 <;> simp

lemma double_eq {k j : ℕ} (hne : k ≠ j) (sw : Bool) (a e d : ℝ) :
    wt v 2 sw (pairPos k j) a e d = doubleCost v k j a e d := by
  funext i
  rw [mass v (double_inj hne)]
  unfold zeros doubleCost
  rw [Finset.prod_filter,Finset.prod_range_succ,Finset.prod_range_succ]
  cases i.testBit 0 <;> cases i.testBit 1 <;> simp [pairPos] <;> ring

include hv ha he hd in
lemma single_pos (k i : ℕ) : 0 < singleCost v k a e d i := by
  rw [← single_eq v k false]
  exact pos v hv ha he hd (single_inj k) _

include hv ha he hd in
lemma double_pos {k j : ℕ} (hne : k ≠ j) (i : ℕ) : 0 < doubleCost v k j a e d i := by
  rw [← double_eq v hne false]
  exact pos v hv ha he hd (double_inj hne) _

lemma single_arm {tree l : Tree} {i : Fin 3} {r : ℝ} (k : ℕ)
    (valid : Valid 1 swapH mark tree)
    (fetch : ∀ x ∈ l, prepend (.A i) x ∈ tree)
    (A : priced V (singleCost v k a e d) l r) :
    (marked a e d).Arm v V {k} (if mark then some k else none)
      (if mark then i else positiveSwap i) r := by
  rw [← single_eq v k swapH] at A
  simpa using arm V v (single_inj k) (by decide) valid fetch A

lemma double_arm {tree l : Tree} {i : Fin 3} {r : ℝ} {k j : ℕ} (hne : k ≠ j)
    (valid : Valid 2 swapH mark tree)
    (fetch : ∀ x ∈ l, prepend (.A i) x ∈ tree)
    (A : priced V (doubleCost v k j a e d) l r) :
    (marked a e d).Arm v V {k,j} (if mark then some j else none)
      (if mark then i else positiveSwap i) r := by
  rw [← double_eq v hne swapH] at A
  have e' : (Finset.range 2).image (pairPos k j) = {k,j} := by
    rw [Finset.range_add_one]
    simp [pairPos]
  have h := arm V v (double_inj hne) (by decide) valid fetch A
  rw [e'] at h
  exact h

include hv he hd in
lemma scale (k : ℕ) :
    Binary.S V (v k * e) (v k * d) = v k * Binary.S V e d := by
  rw [Binary.homogeneity V (mul_pos (hv k) he).le (mul_pos (hv k) hd),
    Binary.homogeneity V he.le hd,mul_div_mul_left _ _ (hv k).ne',mul_assoc]

end Table

open Table

include hv ha he hd in
theorem altJ (k : ℕ) :
    (marked a e d).Arm v V {k} none 1 (Binary.S V (e + v k*d) (v k*a + d)) ∧
    (marked a e d).Arm v V {k} none 2 (Binary.S V (v k*Binary.S V e d) d) := by
  have P := lone V (single_pos v hv ha he hd k)
  have Q := two V (single_pos v hv ha he hd k)
  rw [← scale V v hv he hd k]
  constructor
  · exact single_arm V v (i := 2) k valid_J (l := sun (sum 3 6) (sum 0 5))
      (by decide +kernel) ((Q 3 6 (by decide)).sun (Q 0 5 (by decide)))
  · exact single_arm V v (i := 1) k valid_J (l := sun (sun (leaf 2) (leaf 4)) (leaf 7))
      (by decide +kernel) (((P 2).sun (P 4)).sun (P 7))

include hv ha he hd in
theorem altI (k : ℕ) :
    (marked a e d).Arm v V {k} (some k) 1 (Binary.S V (e + v k*d) d) ∧
    (marked a e d).Arm v V {k} (some k) 2 (Binary.S V (v k*Binary.S V e d) (v k*a + d)) := by
  have P := lone V (single_pos v hv ha he hd k)
  have Q := two V (single_pos v hv ha he hd k)
  rw [← scale V v hv he hd k]
  constructor
  · exact single_arm V v (i := 1) k valid_I (l := sun (sum 3 4) (leaf 7))
      (by decide +kernel) ((Q 3 4 (by decide)).sun (P 7))
  · exact single_arm V v (i := 2) k valid_I (l := sun (sun (leaf 2) (leaf 6)) (sum 0 5))
      (by decide +kernel) (((P 2).sun (P 6)).sun (Q 0 5 (by decide)))

include hv ha he hd in
theorem altW0 (k j : ℕ) (hne : k ≠ j) :
    (marked a e d).Arm v V {k,j} none 1
      (Binary.S V (Binary.S V (Binary.S V (e*v k*v j) (d*v k*v j)) (d*v k))
        (a*v k + Binary.S V (e+d*v j) (a*v j+d))) ∧
    (marked a e d).Arm v V {k,j} none 2
      (Binary.S V (Binary.S V (e*v j+d*v k*v j) (a*v k*v j+d*v j))
        (Binary.S V (Binary.S V (e*v k) (d*v k)) d)) := by
  have P := lone V (double_pos v hv ha he hd hne)
  have Q := two V (double_pos v hv ha he hd hne)
  have left := (Q 6 8 (by decide)).sun (Q 0 14 (by decide))
  have tail := ((P 5).sun (P 13)).sun (P 11)
  have head := ((P 4).sun (P 12)).sun (P 9)
  have inner := (Q 7 10 (by decide)).sun (Q 2 15 (by decide))
  constructor
  · exact double_arm V v (i := 2) hne valid_W₀
      (l := sun G (add 1 (sun (sum 7 10) (sum 2 15)))) (by decide +kernel)
      (head.sun ((P 1).add inner))
  · exact double_arm V v (i := 1) hne valid_W₀ (l := sun L F)
      (by decide +kernel) (left.sun tail)

include hv ha he hd in
theorem altW1 (k j : ℕ) (hne : k ≠ j) :
    (marked a e d).Arm v V {k,j} (some j) 1
      (Binary.S V (Binary.S V (Binary.S V (e*v k*v j) (d*v k*v j)) (d*v k))
        (a*v k + Binary.S V (e+d*v j) d)) ∧
    (marked a e d).Arm v V {k,j} (some j) 2
      (Binary.S V (Binary.S V (e*v j+d*v k*v j) (a*v k*v j+d*v j))
        (a*v j + Binary.S V (Binary.S V (e*v k) (d*v k)) d)) := by
  have P := lone V (double_pos v hv ha he hd hne)
  have Q := two V (double_pos v hv ha he hd hne)
  have left := (Q 6 8 (by decide)).sun (Q 0 14 (by decide))
  have tail := ((P 5).sun (P 13)).sun (P 11)
  have head := ((P 4).sun (P 12)).sun (P 9)
  have inner := (Q 7 10 (by decide)).sun (P 15)
  constructor
  · exact double_arm V v (i := 1) hne valid_W₁ (l := sun G (add 1 D))
      (by decide +kernel) (head.sun ((P 1).add inner))
  · exact double_arm V v (i := 2) hne valid_W₁ (l := sun L (add 2 F))
      (by decide +kernel) (left.sun ((P 2).add tail))

end Shannon.Schedule
