module

public import Shannon.Pooled.Witness

@[expose] public section

/-! # Sampling the projected intervals on any odd grid -/

namespace Shannon.IntervalWitness
noncomputable section
open Set MeasureTheory
variable {e r : ℝ} {m n : ℕ}

/-- All grid letters in the same open arc use the same cyclic shift. -/
lemma align [NeZero m] (hlen : (m:ℝ)*(1+e) ≤ 2*n) (t : UnitAddCircle) :
    ∃ c : ZMod m, ∀ a : ZMod m, ZMod.toAddCircle a + t ∈ band (-e) 1 →
      ∃ i : Fin n, a+c = (i.val : ZMod m) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let b := frac (t+angle e)
  refine ⟨(⌊(m:ℝ)*b⌋ : ℤ),?_⟩
  rintro a ⟨s,⟨hs,ht⟩,he⟩
  have ha : (((s+e)/2-((a.val:ℝ)/m+b) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_add,← ZMod.toAddCircle_apply,← angle_apply,
      map_add,he,show (b : UnitAddCircle) = t+angle e from coe_frac _,add_assoc,sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp ha
  rw [zsmul_eq_mul,mul_one] at hj
  let v := (m:ℝ)*((s+e)/2)
  have hv : v = (m:ℝ)*b+(((a.val:ℤ)+(m:ℤ)*j : ℤ):ℝ) := by
    dsimp [v]
    push_cast
    rw [hj]
    field_simp
    ring
  have hv₀ : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr (mul_nonneg hp.le (by linarith))
  have hv₁ : ⌊v⌋ < (n:ℤ) := Int.floor_lt.mpr (by
    unfold v
    push_cast
    nlinarith)
  refine ⟨⟨⌊v⌋.toNat,by omega⟩,?_⟩
  suffices h : a+(⌊(m:ℝ)*b⌋ : ℤ) = (⌊v⌋ : ZMod m) by
    change a+(⌊(m:ℝ)*b⌋ : ℤ) = (⌊v⌋.toNat:ZMod m)
    rwa [← Int.cast_natCast ⌊v⌋.toNat,Int.toNat_of_nonneg hv₀]
  rw [hv,Int.floor_add_intCast]
  push_cast
  simp [add_comm]

/-- Transfer an interval witness without losing any factor for its projection. -/
theorem transfer (h : IntervalWitness e r) (hm : Odd m) (hn : 0 < n)
    (hlen : (m:ℝ)*(1+e) ≤ 2*n) (a : ZMod m) :
    r*m < capacity (induced (arc m n a)) := by
  classical
  have hm₀ : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  have : NeZero m := ⟨hm₀.ne'⟩
  let A := arc m n a
  have : Nonempty A := ⟨_,⟨⟨0,hn⟩,rfl⟩⟩
  obtain ⟨d,k,s,hd,E,hE,hk,⟨f,_,hf⟩,hv⟩ := h
  obtain ⟨t,B,hB,hsize⟩ := sample_grid m hE
  choose c hc using fun i => align hlen ((2^k:ℕ) • t i)
  have sub (x : B) (i) : a+((2^k : ℕ) • x.val i+c i) ∈ A := by
    have h : ZMod.toAddCircle ((2^k : ℕ) • x.val i) + (2^k:ℕ) • t i ∈ band (-e) 1 := by
      rw [map_nsmul,← smul_add]
      exact hk _ (hB _ x.property) i
    obtain ⟨j,hj⟩ := hc i _ h
    exact ⟨j,congrArg (a+·) hj.symm⟩
  let w (x : B) (i) : A := ⟨_,sub x i⟩
  obtain ⟨rnk,hrnk⟩ := rank_real fun x : B => -f (grid t x.val)
  have hc' := (ZMod.isUnit_iff_coprime (2^k) m).mpr ((Nat.coprime_two_left.mpr hm).pow_left k)
  have h₁ : (B.card:ℝ) ≤ capacity (induced A)^d := by
    rw [← Fintype.card_coe]
    apply list_bound (H := induced A) (fun _ => rfl) hd w rnk
    intro x y z eq
    have he : x.val + z.val = y.val + y.val := by
      funext i
      have H : a+((2^k:ℕ) • x.val i+c i)+(a+((2^k:ℕ) • z.val i+c i)) =
          a+((2^k:ℕ) • y.val i+c i)+(a+((2^k:ℕ) • y.val i+c i)) := eq i
      rw [add_add_add_comm a,add_add_add_comm a _ a,add_right_inj,
        add_add_add_comm _ (c i),add_add_add_comm _ (c i),add_left_inj,
        ← smul_add,← smul_add,nsmul_eq_mul,nsmul_eq_mul] at H
      exact hc'.mul_right_inj.mp H
    obtain ⟨hp,hq⟩ := hf _ (hB _ x.property) _ (hB _ y.property) _ (hB _ z.property)
      (grid_ap t he)
    by_cases h : -f (grid t x.val) < -f (grid t y.val)
    · exact .inl (hrnk x y h)
    by_cases h' : -f (grid t z.val) < -f (grid t y.val)
    · exact .inr (.inl (hrnk z y h'))
    have hh := grid_cancel ((Nat.coprime_two_left.mpr hm).pow_left s) t (hq (by norm_num at hp ⊢; linarith))
    rw [hh] at he
    exact .inr (.inr ⟨Subtype.ext hh,Subtype.ext (add_left_cancel he).symm⟩)
  have hp := one_le_capacity (H := induced A) (fun _ => rfl)
  apply lt_of_pow_lt_pow_left₀ d (by linarith : 0 ≤ capacity (induced A))
  rw [mul_comm,mul_pow]
  exact (mul_lt_mul_of_pos_left hv (by positivity)).trans_le (hsize.trans h₁)

end
end Shannon.IntervalWitness
