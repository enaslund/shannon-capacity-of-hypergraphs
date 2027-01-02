module

public import Shannon.Products

@[expose] public section

/-!
# Substitution in ordered quotients

For each label sequence use an inner code on every fiber of the labeling.
Ordering the resulting words by decreasing total score retains all fibers.
-/

namespace Shannon.Graph

open Finset Filter Topology DirectedOrder

variable {ι : Type} [Fintype ι] {G : Graph} {B : ι → Graph}
  {f : ∀ i, B i → G} {r : ι → ℕ}

omit [Fintype ι] in
theorem Blocks.prod (h : Blocks G B f r) (F : Graph) :
    Blocks (F ⊠ G) (fun i => F ⊠ B i) (fun i x => (x.1, f i x.2)) r :=
  ⟨fun i _ _ _ e => ⟨e.1, h.1 i _ _ _ e.2⟩,
    fun _ _ _ _ _ _ e => h.2 _ _ _ _ _ _ e.2⟩

variable [DecidableEq ι]

private abbrev slots {n : ℕ} (l : Fin n → ι) (i : ι) := {t // l t = i}

private lemma substitution [Nonempty G] (h : Blocks G B f r)
    (C : ∀ i n, Code (B i) n) {n : ℕ} (hn : 0 < n) :
    ∑ l : Fin n → ι, ∏ i, (C i (Fintype.card (slots l i))).size ≤ G.cap ^ n := by
  let I (l : Fin n → ι) := ∀ i, (C i (Fintype.card (slots l i))).I
  let read (l : Fin n → ι) (x : I l) (i : ι) (t : slots l i) :=
    (C i _).word (x i) (Fintype.equivFin _ t)
  let w (x : Σ l, I l) (t : Fin n) :=
    f (x.1 t) (read x.1 x.2 (x.1 t) ⟨t, rfl⟩)
  have at_slot (l) (x : I l) (i) (t : slots l i) :
      w ⟨l,x⟩ t.val = f i (read l x i t) := by
    rcases t with ⟨t, rfl⟩
    rfl
  let R : Weak ι := fun i j k => ∃ x y z, G.H (f i x) (f j y) (f k z)
  have ho : DirectedOrder R r := by
    rintro i j k ⟨x,y,z,e⟩
    exact h.2 i j k x y z e
  let rank (x : Σ l, I l) := n * (∑ i, score r i) - (level r x.1).val
  have hd : DirectedOrder (fun x y z => power G.H n (w x) (w y) (w z)) rank := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ e
    refine or_iff_not_imp_left.mpr fun hx => or_iff_not_imp_left.mpr fun hz => ?_
    change ¬ _ - (level r a).val < _ - (level r b).val at hx
    change ¬ _ - (level r c).val < _ - (level r b).val at hz
    have e' (t : Fin n) : R (a t) (b t) (c t) := ⟨_,_,_,e t⟩
    obtain ⟨rfl,rfl⟩ := ho.level_eq e' (by omega) (by omega)
    have he (i : ι) : x i = y i ∧ y i = z i := by
      apply (C i _).ok
      intro j
      obtain ⟨t, rfl⟩ := (Fintype.equivFin (slots a i)).surjective j
      have u := e t.val
      rw [at_slot, at_slot, at_slot] at u
      exact h.1 i _ _ _ u
    exact ⟨congrArg (Sigma.mk a) (funext fun i => (he i).1),
      congrArg (Sigma.mk a) (funext fun i => (he i).2)⟩
  simpa only [Fintype.card_sigma, I, Fintype.card_pi, Nat.cast_sum, Nat.cast_prod, Code.size,
    cap] using list_bound G.diag hn w rank hd

omit [DecidableEq ι] in
theorem Blocks.sum_le (h : Blocks G B f r) : ∑ i, (B i).cap ≤ G.cap := by
  classical
  rcases isEmpty_or_nonempty G with hG | hG
  · have hz (i) : (B i).cap ≤ 0 := by
      have : IsEmpty (B i) := Function.isEmpty (f i)
      simpa using (B i).le_card
    exact (sum_nonpos fun i _ => hz i).trans G.nonneg
  have ht : Tendsto (fun a => a * ∑ i, (B i).cap) (𝓝[<] (1 : ℝ)) (𝓝 (∑ i, (B i).cap)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (a := (1 : ℝ)) (s := Set.Iio 1)
      (tendsto_id.mul_const (∑ i, (B i).cap))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with a ha
  choose c hc hh using fun i => (B i).codes ha.1 ha.2
  choose C hC using hh
  apply remove_factor G.nonneg (prod_pos (s := univ) fun i _ => hc i)
  intro n hn
  let b i := a * (B i).cap
  have he : (a * ∑ i, (B i).cap)^n = ∑ l : Fin n → ι, ∏ t, b (l t) := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) i => b i)]
    simp [b, mul_sum]
  rw [he, mul_sum]
  apply le_trans _ (substitution h C hn)
  apply sum_le_sum
  intro l _
  rw [← Fintype.prod_fiberwise l (fun t => b (l t)), ← prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun i _ => mul_nonneg (hc i).le
      (prod_nonneg fun t _ => mul_nonneg ha.1.le (B _).nonneg)
  intro i _
  have he' (t : slots l i) : b (l t.val) = b i := congrArg _ t.property
  simpa only [he', prod_const, card_univ] using hC i (Fintype.card (slots l i))

end Shannon.Graph

