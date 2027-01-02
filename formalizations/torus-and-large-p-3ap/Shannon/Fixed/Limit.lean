module

public import Shannon.Fixed.Induction
public import Shannon.Bits

@[expose] public section

/-! # The dyadic supremum as a monotone limit -/

namespace Shannon
open Finset Filter Topology
noncomputable section

variable {k l : ℕ}

lemma levels_nonempty (k) : (levels k).Nonempty :=
  ⟨_,1,one_pos,∅,fun _ h => False.elim <| notMem_empty _ h,rfl⟩

lemma levels_subset (hk : 0 < k) : levels k ⊆ dyadicRates := by
  rintro _ ⟨m,hm,h⟩
  exact ⟨k,m,hk,hm,h⟩

lemma levels_bdd (hk : 0 < k) : BddAbove (levels k) :=
  (show BddAbove dyadicRates from ⟨1,dyadicRates_one⟩).mono (levels_subset hk)

lemma rhoAt_le (hk : 0 < k) : rhoAt k ≤ rho :=
  csSup_le (levels_nonempty k) fun _ h =>
    le_csSup ⟨1,dyadicRates_one⟩ (levels_subset hk h)

lemma rhoAt_bound {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ n, ∀ S : Finset (Digits k n), EvenSteps S → Dyad.density S ≤ a^n) :
    rhoAt k ≤ a := by
  apply csSup_le (levels_nonempty k)
  rintro _ ⟨m,hm,S,hS,rfl⟩
  have hd := hb m S hS
  rw [Dyad.density_eq] at hd
  exact (Real.rpow_le_rpow (by unfold proportion; positivity : 0 ≤ proportion S)
    hd (show 0 ≤ (m:ℝ)⁻¹ by positivity)).trans_eq (Real.pow_rpow_inv_natCast ha hm.ne')

theorem rhoAt_lt_one (hk : 0 < k) : rhoAt k < 1 := by
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨a,ha,ha',hv⟩ := Dyad.fixed k
    exact (rhoAt_bound ha.le hv).trans_lt ha'

theorem rhoAt_one : rhoAt 1 = 1/2 := by
  refine le_antisymm (rhoAt_bound (by norm_num) Dyad.density_two)
    (le_csSup (levels_bdd one_pos) ⟨1,one_pos,{0},?_,?_⟩)
  · simp [EvenSteps]
  simp [proportion,Digits,ZMod.card]

theorem rhoAt_mono (hk : 0 < k) (hkl : k ≤ l) : rhoAt k ≤ rhoAt l := by
  apply csSup_le (levels_nonempty k)
  rintro _ ⟨m,hm,S,hS,rfl⟩
  let π := ZMod.castHom (pow_dvd_pow 2 hkl) (ZMod (2^k))
  let f (x : Digits l m) : Digits k m := π ∘ x
  have hs : Function.Surjective f := by
    intro y
    choose x hx using fun i => ZMod.castHom_surjective (pow_dvd_pow 2 hkl) (y i)
    exact ⟨x,funext hx⟩
  have ha (x y) : f (x+y) = f x + f y := funext fun i => map_add π _ _
  let A := univ.filter fun x => f x ∈ S
  have he : EvenSteps A := by
    intro x hx y hy z hz h
    have hp := hS _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 _ (mem_filter.mp hz).2
      (by rw [← ha,← ha,h])
    by_contra hn
    obtain ⟨i,hi⟩ := Dyad.Affine.some_unit ⟨l,rfl⟩ hn
    let g := ZMod.castHom (dvd_pow_self 2 hk.ne') (ZMod 2)
    have hu := (hi.map π).map g
    obtain ⟨d,hd⟩ := hp
    have he : π ((x-y) i) = d i + d i := by
      rw [Pi.sub_apply,map_sub]
      exact congrFun hd i
    rw [he,map_add,show ∀ a : ZMod 2, a+a = 0 by decide] at hu
    exact not_isUnit_zero hu
  have hd : proportion A = proportion S := by
    change (A.card : ℝ) / _ = (S.card : ℝ) / _
    rw [← Dyad.density_eq,← Dyad.density_eq]
    simpa only [Dyad.density,Dyad.check,A,mem_filter,mem_univ,true_and] using
      Dyad.uniform f ha hs (Dyad.check S)
  exact le_csSup (levels_bdd (hk.trans_le hkl)) ⟨m,hm,A,he,by rw [hd]⟩

theorem tendsto_rhoAt : Tendsto rhoAt atTop (𝓝 rho) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,⟨k,m,hk,hm,S,hS,he⟩,hr⟩ :=
      (lt_csSup_iff ⟨1,dyadicRates_one⟩ dyadicRates_nonempty).mp ha
    have h : r ≤ rhoAt k := le_csSup (levels_bdd hk) ⟨m,hm,S,hS,he⟩
    exact eventually_atTop.2 ⟨k,fun _ hl => hr.trans_le (h.trans (rhoAt_mono hk hl))⟩
  exact fun _ ha => eventually_atTop.2 ⟨1,fun _ hl => (rhoAt_le hl).trans_lt ha⟩

end
end Shannon
