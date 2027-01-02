module

public import Shannon.Bits

@[expose] public section

namespace Shannon
noncomputable section
open MeasureTheory Finset

lemma stretch (n : ℕ) {q : ℕ} (hq : 0 < q) :
    MeasurePreserving (fun x : Torus n => q • x) := by
  simpa only [natCast_zsmul] using Measure.measurePreserving_zsmul
    (volume : Measure (Torus n)) (show (q:ℤ) ≠ 0 by omega)

namespace Dyadic

lemma bank {G X ι : Type} [Fintype G] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    (S : Finset G) {f : ι → X → G} (hf : ∀ i, Measurable (f i))
    {A : Set X} (hA : MeasurableSet A) (s : Finset ι) :
    ∃ K ⊆ A, MeasurableSet K ∧ proportion S ^ s.card * volume.real A ≤ volume.real K ∧
      ∀ i ∈ s, ∃ t, ∀ x ∈ K, f i x - t ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A,Set.Subset.rfl,hA,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨K,hK,hm,hv,hs⟩ := ih
    obtain ⟨t,ht,h⟩ := translate S (hf i) hm
    refine ⟨_,fun _ hx => hK hx.1,ht,?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left hv (by unfold proportion; positivity)).trans h
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨t,fun _ hx => hx.2⟩
    obtain ⟨u,hu⟩ := hs j hj
    exact ⟨u,fun _ hx => hu _ hx.1⟩

variable {m k n B : ℕ} {S : Finset (Digits k m)}

/-- In a synchronized group every copy lodges its test at the same
position. Together the tests remove all B extra factors of two. -/
lemma recover {P : ℕ} (hk : 0 < k) (hd : 2^k ∣ P) (hs : EvenSteps S)
    {u v w : Torus m} (hap : u+w = v+v)
    (ht : ∀ e < B, ∃ t : Digits k m,
      (fun j => digit k (2^(e+1)*P) (u j)) - t ∈ S ∧
      (fun j => digit k (2^(e+1)*P) (v j)) - t ∈ S ∧
      (fun j => digit k (2^(e+1)*P) (w j)) - t ∈ S)
    (h : (2^B * P) • u = (2^B * P) • v) : P • u = P • v := by
  induction B with
  | zero => simpa using h
  | succ B ih =>
    apply ih (fun e he => ht _ (he.trans (Nat.lt_succ_self _)))
    obtain ⟨t,hu,hv,hw⟩ := ht B (Nat.lt_succ_self _)
    have he := hs _ hu _ hv _ hw (by
      rw [sub_add_sub_comm,sub_add_sub_comm _ _ _ t]
      exact congrArg (· - (t+t)) (funext fun j =>
        digit_ap (dvd_mul_of_dvd_right hd _) (congrFun hap j) (congrFun h j)))
    rw [sub_sub_sub_cancel_right] at he
    rw [pow_succ',mul_assoc] at he h
    funext j
    apply descend (k := k) hk (congrFun h j)
    obtain ⟨l,hl⟩ := he
    exact ⟨l j,congrFun hl j⟩

def Recovers (m n P B : ℕ) (K : Set (Torus (m*n))) :=
  ∀ x y z, inside K x y z → ∀ i : Fin n,
    (∀ j, (2^B*P) • groupT m n x j i = (2^B*P) • groupT m n y j i) →
    ∀ j, P • groupT m n x j i = P • groupT m n y j i

lemma guard (n B : ℕ) {P : ℕ} (hk : 0 < k) (hd : 2^k ∣ P) (hs : EvenSteps S)
    {A : Set (Torus (m*n))} (ha : MeasurableSet A) :
    ∃ K ⊆ A, MeasurableSet K ∧ proportion S^(n*B) * volume.real A ≤ volume.real K ∧
      Recovers m n P B K := by
  let f (i : Fin n × Fin B) (x : Torus (m*n)) : Digits k m :=
    fun j => digit k (2^(i.2.val+1)*P) (groupT m n x j i.1)
  have hf (i) : Measurable (f i) := by
    have := (groupT_preserves m n).measurable
    unfold f
    fun_prop
  obtain ⟨K,hK,hm,hv,ht⟩ := bank S hf ha Finset.univ
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
  refine ⟨K,hK,hm,hv,?_⟩
  rintro x y z ⟨hx,hy,hz,e⟩ i h j
  let U (x : Torus (m*n)) : Torus m := fun a => groupT m n x a i
  have ea : U x + U z = U y + U y := funext fun a => congrFun
    (congrFun (congrArg (groupT m n) e) a) i
  have ht' (l) (hl : l < B) := ht (i,⟨l,hl⟩) (mem_univ _)
  exact congrFun (recover (B := B) hk hd hs ea (fun l hl => by
    obtain ⟨t,ht⟩ := ht' l hl
    exact ⟨t,ht _ hx,ht _ hy,ht _ hz⟩) (funext h)) j

end Dyadic
end
end Shannon
