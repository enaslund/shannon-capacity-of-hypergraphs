module

public import Shannon.LogOffset

@[expose] public section

/-!
# Combining estimates computed at different points

The positive and negative packed coefficients stay unchanged. For each
one, price the change in its logarithmic reference once, after adding the
comparisons that share a point. Integer division rounds down on both signs.
-/

namespace Shannon.Tangent.Bill

def charge (n a b : ℕ) : ℤ :=
  if n = 0 then 0 else
    n * ((a:ℤ)-b) * (5*a+ (b:ℤ)) / (2*(a:ℤ)*(a+2*(b:ℤ)))

private lemma charge_le (n : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (charge n a b:ℝ) ≤ n*(Real.log a - Real.log b) := by
  unfold charge
  split
  next h => simp [h]
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logOffset ha' hb') (Nat.cast_nonneg n))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  have e := Int.ediv_mul_le ((n:ℤ)*(a-b)*(5*a+b)) (show 2*(a:ℤ)*(a+2*b) ≠ 0 by positivity)
  have d := Int.cast_mono (R := ℝ) e
  push_cast at d
  simpa only [mul_assoc] using d

/-- Split a packed vector into halves. Empty intervals have zero cost.
A tree of depth 12 covers all 2589 slots without retaining a copy of
each long suffix during reduction. -/
def offset (r s : Digits) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, i, a => charge a (r i) (s i)
  | d+1, n, i, a =>
    if a = 0 then 0 else
      let k := n/2
      let m := radix^k
      offset r s d k i (a%m) + offset r s d (n-k) (i+k) (a/m)

private lemma offset_zero (r s : Digits) (d n i : ℕ) : offset r s d n i 0 = 0 := by
  cases d <;> simp [offset,charge]

private lemma halve (r s : Digits) (d n i a : ℕ) :
    offset r s (d+1) n i a =
      offset r s d (n/2) i (a % radix^(n/2)) +
      offset r s d (n-n/2) (i+n/2) (a / radix^(n/2)) := by
  rw [offset]
  split
  · subst a
    simp [offset_zero]
  · rfl

private lemma pack_lt (n : ℕ) (f : Digits) (h : ∀ k < n, f k < radix) :
    pack n f < radix^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Finset.sum_range_succ,pow_succ]
    calc
      _ < radix^n + f n * radix^n :=
        Nat.add_lt_add_right (ih fun i hi => h i (by omega)) _
      _ = radix^n * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

private lemma pack_split (f : Digits) (m n : ℕ) :
    pack (m+n) f = pack m f + radix^m * pack n (fun k => f (m+k)) := by
  simp only [pack,Finset.sum_range_add,Finset.mul_sum,pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

private lemma offset_le {r s : Digits} (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (d n i : ℕ) (hn : n ≤ 2^d) (f : Digits) (hf : ∀ k < n, f k < radix) :
    (offset r s d n i (pack n f):ℝ) ≤
      ∑ k ∈ Finset.range n, (f k:ℝ)*(Real.log (r (i+k)) - Real.log (s (i+k))) := by
  induction d generalizing n i f with
  | zero =>
    have h : n ≤ 1 := hn
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · simp [pack,offset_zero]
    · simpa [offset,pack] using charge_le (f 0) (hr i) (hs i)
  | succ d ih =>
    rw [pow_succ] at hn
    let m := n/2
    let q := n-m
    have he : m+q = n := by unfold q m; omega
    have hl := pack_lt m f (fun k hk => hf k (by omega))
    have hp : 0 < radix^m := pow_pos (by decide) _
    have e := pack_split f m q
    rw [he] at e
    rw [halve,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hl,zero_add,Int.cast_add,← he,Finset.sum_range_add,he]
    apply add_le_add (ih m i (by omega) f (fun k hk => hf k (by omega)))
    simpa only [Nat.add_assoc] using
      ih q (i+m) (by omega) (fun k => f (m+k)) (fun k hk => hf _ (by omega))

def rebase (r s : Digits) (p : Bill) : Bill :=
  if p.terms.top < radix then
    let d := offset r s 12 slots 0 p.terms.pos + offset s r 12 slots 0 p.terms.neg
    ⟨p.credit+d.toNat,p.debit+(-d).toNat,p.terms⟩
  else zero

theorem Sound.rebase {r s : Digits} {x y : ℕ → ℝ} {p : Bill} (h : Sound x p)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (he : ∀ i, x i = y i + (Real.log (r i) - Real.log (s i))) :
    Sound y (p.rebase r s) := by
  unfold Bill.rebase
  split
  next ht =>
    obtain ⟨_,⟨f,g,hf,hg,k,rfl⟩,l⟩ := h
    refine ⟨dot y f g slots,⟨f,g,hf,hg,k,rfl⟩,?_⟩
    let d := offset r s 12 slots 0 p.terms.pos + offset s r 12 slots 0 p.terms.neg
    have u : (d:ℝ) ≤ dot x f g slots - dot y f g slots := by
      unfold d
      rw [hf,hg,Int.cast_add]
      have size : slots ≤ 2^12 := by decide +kernel
      refine le_trans (add_le_add (offset_le hr hs 12 slots 0 size f (fun i h => (k i h).1.trans_lt ht))
        (offset_le hs hr 12 slots 0 size g (fun i h => (k i h).2.trans_lt ht))) ?_
      rw [dot,dot,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [he,zero_add]
      exact le_of_eq (by ring)
    have e : (d.toNat:ℝ) - (-d).toNat = d := by exact_mod_cast Int.toNat_sub_toNat_neg d
    change ((p.credit+d.toNat:ℕ):ℝ)+_ ≤ ((p.debit+(-d).toNat:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_add]
    linarith only [u,e,l]
  next => exact sound_zero

end Shannon.Tangent.Bill
