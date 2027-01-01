module

public import Shannon.Blocks
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A simultaneous multiplicative valuation

Take the compact closure of the normalized functions
    F_X(G) = cap(X ⊠ G) / cap(X).
These functions respect ordered quotients and satisfy F(G ⊠ G) ≤ F(G)².
Changing context by G sends F to H ↦ F(G ⊠ H)/F(G).

To impose multiplicativity at G, minimize F(G) on a compact invariant
family. The change of context preserves this minimum and increases every
other coordinate there. Maximizing finite sums of coordinates gives a fixed point by compactness. The fixed
point condition is closed and is preserved under every further change
of context. Compactness lets us impose these conditions simultaneously,
starting with any chosen target.
-/

namespace Shannon
open Graph Set Filter Topology

/-- Values of finite ternary relations, including those on the empty alphabet. -/
structure Valuation where
  val : Graph → ℝ
  bounds : ∀ G, G.cap ≤ val G ∧ val G ≤ Fintype.card G
  multiply : ∀ G H, val (G ⊠ H) = val G * val H
  quotient : ∀ {ι : Type} [Fintype ι] {G : Graph} {B : ι → Graph}
    {f : ∀ i, B i → G} {r : ι → ℕ}, G.Blocks B f r → ∑ i, val (B i) ≤ val G

namespace Valuation
noncomputable section

private abbrev Price := Graph → ℝ

private def point (X : Graph) : Price := fun G => (X ⊠ G).cap / X.cap

private def K : Set Price := closure {v | ∃ X : Graph, Nonempty X ∧ v = point X}

private lemma transfer {p : Price → Prop} (cl : IsClosed {v | p v})
    (h : ∀ X : Graph, Nonempty X → p (point X)) {v} (hv : v ∈ K) : p v :=
  closure_minimal (t := {v | p v}) (by rintro _ ⟨X,hX,rfl⟩; exact h X hX) cl hv

private def box : Set Price := {v | ∀ G : Graph, v G ∈ Icc G.cap (Fintype.card G : ℝ)}

private lemma compact_box : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc

private lemma in_box : K ⊆ box := by
  refine closure_minimal ?_ compact_box.isClosed
  rintro _ ⟨X,hX,rfl⟩ G
  exact ⟨(le_div_iff₀' X.pos).mpr (X.le_prod G), (div_le_iff₀' X.pos).mpr (X.prod_le G)⟩

private lemma compact : IsCompact K :=
  compact_box.of_isClosed_subset isClosed_closure in_box

private lemma initial : Graph.cap ∈ K := by
  let U : Graph := ⟨Unit, fun _ _ _ => True, fun _ => trivial⟩
  have : Nonempty U := ⟨()⟩
  have hu : U.cap = 1 := le_antisymm (by simpa [U] using U.le_card) (one_le_capacity U.diag)
  refine subset_closure ⟨U, this, funext fun G => ?_⟩
  change G.cap = (U ⊠ G).cap / U.cap
  rw [hu, div_one]
  exact le_antisymm (read_le (f := fun x => ((),x)) (fun _ _ _ e => e.2))
    (read_le (f := fun x => x.2) (fun _ _ _ e => ⟨trivial,e⟩))

private def shift (G : Graph) (v : Price) : Price :=
  fun H => v (G ⊠ H) / max 1 (v G)

private lemma shift_apply {v : Price} (h : v ∈ K) (G H : Graph) [Nonempty G] :
    shift G v H = v (G ⊠ H) / v G := by
  rw [shift, max_eq_right ((one_le_capacity G.diag).trans (in_box h G).1)]

private lemma stable (G : Graph) [Nonempty G] : MapsTo (shift G) K K := by
  apply MapsTo.closure
  · rintro _ ⟨X,hX,rfl⟩
    have hx : Nonempty (X ⊠ G) := inferInstanceAs (Nonempty (X × G))
    refine ⟨X ⊠ G,hx,funext fun H => ?_⟩
    have he : (X ⊠ G ⊠ H).cap = ((X ⊠ G) ⊠ H).cap := by
      apply le_antisymm
      · exact read_le (f := fun x => ((x.1,x.2.1),x.2.2)) fun _ _ _ e =>
          ⟨e.1.1,e.1.2,e.2⟩
      · exact read_le (f := fun x => (x.1.1,x.1.2,x.2)) fun _ _ _ e =>
          ⟨⟨e.1,e.2.1⟩,e.2.2⟩
    rw [shift_apply (subset_closure ⟨X,hX,rfl⟩)]
    unfold point
    rw [he, div_div_div_cancel_right₀ X.pos.ne']
  · apply continuous_pi
    intro H
    exact (continuous_apply _).div (continuous_const.max (continuous_apply _))
      (fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')

private lemma square {v : Price} (h : v ∈ K) (G : Graph) : v (G ⊠ G) ≤ v G ^ 2 := by
  apply transfer (p := fun w => w (G ⊠ G) ≤ w G ^ 2)
    (isClosed_le (continuous_apply _) ((continuous_apply _).pow _)) _ h
  intro X hX
  have hr : Reads ((X ⊠ G ⊠ G) ⊠ X) ((X ⊠ G) ⊠ X ⊠ G)
      (fun x => ((x.1.1,x.1.2.1),(x.2,x.1.2.2))) := by
    exact fun _ _ _ e => ⟨⟨e.1.1,e.1.2,e.2.2⟩,e.2.1⟩
  have hx := X.pos
  unfold point
  field_simp
  exact ((X ⊠ G ⊠ G).le_prod X).trans ((read_le hr).trans (X ⊠ G).square_le)

private lemma swap {v : Price} (h : v ∈ K) (G H A : Graph) :
    v (G ⊠ H ⊠ A) = v (H ⊠ G ⊠ A) := by
  apply transfer (p := fun w => w (G ⊠ H ⊠ A) = w (H ⊠ G ⊠ A))
    (isClosed_eq (continuous_apply _) (continuous_apply _)) _ h
  intro X hX
  have e (F J : Graph) : (X ⊠ F ⊠ J ⊠ A).cap ≤ (X ⊠ J ⊠ F ⊠ A).cap :=
    read_le (f := fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2)) fun _ _ _ t =>
      ⟨t.1, t.2.2.1, t.2.1, t.2.2.2⟩
  unfold point
  rw [le_antisymm (e G H) (e H G)]

private lemma commute {v : Price} (h : v ∈ K) (G H : Graph) :
    v (G ⊠ H) = v (H ⊠ G) := by
  apply transfer (p := fun w => w (G ⊠ H) = w (H ⊠ G))
    (isClosed_eq (continuous_apply _) (continuous_apply _)) _ h
  intro X hX
  have e (F J : Graph) : (X ⊠ F ⊠ J).cap ≤ (X ⊠ J ⊠ F).cap :=
    read_le (f := fun x => (x.1, x.2.2, x.2.1)) fun _ _ _ t => ⟨t.1, t.2.2,t.2.1⟩
  unfold point
  rw [le_antisymm (e G H) (e H G)]

/-- Prescribing multiplicativity at G is an invariant closed condition. -/
private def factors (G : Graph) : Set Price := {v | ∀ H, v (G ⊠ H) = v G * v H}

private lemma closed (G : Graph) : IsClosed (factors G) := by
  unfold factors
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _)
    (by fun_prop)

private lemma preserved (G X : Graph) [Nonempty X] {v : Price} (hv : v ∈ K)
    (he : v ∈ factors G) : shift X v ∈ factors G := by
  have hx := X.pos.trans_le (in_box hv X).1
  intro H
  rw [shift_apply hv, shift_apply hv, shift_apply hv, swap hv, he, commute hv X G,
    he, mul_div_cancel_right₀ _ hx.ne', mul_div_assoc]

private lemma vanish {v : Price} (hv : v ∈ K) (G : Graph) [IsEmpty G] : v G = 0 := by
  obtain ⟨a,b⟩ := in_box hv G
  exact le_antisymm (by simpa using b) (G.nonneg.trans a)

private lemma minimum {s : Set Price} (hs : IsCompact s) (sub : s ⊆ K)
    (inv : ∀ (G : Graph) [Nonempty G], MapsTo (shift G) s s)
    (G : Graph) {u : Price} (hu : u ∈ s) (mn : IsMinOn (fun v => v G) s u) :
    ∃ v ∈ s, v G = u G ∧ v ∈ factors G := by
  rcases isEmpty_or_nonempty G with e | e
  · refine ⟨u,hu,rfl,fun H => ?_⟩
    have : IsEmpty (G ⊠ H) := inferInstanceAs (IsEmpty (G × H))
    rw [vanish (sub hu) G, vanish (sub hu) (G ⊠ H), zero_mul]
  let t := s ∩ {v | v G = u G}
  have ht : IsCompact t := hs.inter_right (isClosed_eq (continuous_apply _) continuous_const)
  let A := fun H : Graph => {v : Price | v (G ⊠ H) = v G * v H}
  have cl (H : Graph) : IsClosed (A H) := isClosed_eq (continuous_apply _)
    (by fun_prop)
  suffices hh : (t ∩ ⋂ H, A H).Nonempty by
    obtain ⟨v,⟨hv,hv'⟩,ha⟩ := hh
    exact ⟨v,hv,hv',mem_iInter.mp ha⟩
  apply ht.inter_iInter_nonempty A cl
  intro Z
  let f := fun v : Price => ∑ H ∈ Z, v H
  have cf : Continuous f := continuous_finsetSum _ (fun H _ => continuous_apply H)
  obtain ⟨v, ⟨hv,hv'⟩, mx⟩ := ht.exists_isMaxOn ⟨u,hu,rfl⟩ cf.continuousOn
  have kv := sub hv
  change v G = u G at hv'
  have p := G.pos.trans_le (in_box kv G).1
  have h₀ : shift G v ∈ t := by
    refine ⟨inv G hv, le_antisymm ?_ (mn (inv G hv))⟩
    rw [shift_apply kv, ← hv', div_le_iff₀ p, ← sq]
    exact square kv G
  have inc (H : Graph) : v H ≤ shift G v H := by
    rw [shift_apply kv]
    rcases isEmpty_or_nonempty H with hH | hH
    · rw [vanish kv H]
      exact div_nonneg ((G ⊠ H).nonneg.trans (in_box kv _).1) p.le
    have h : u G ≤ shift H v G := mn (inv H hv)
    rw [shift_apply kv, commute kv H G, ← hv',
      le_div_iff₀ (H.pos.trans_le (in_box kv H).1)] at h
    exact (le_div_iff₀' p).mpr h
  have htotal : f v = f (shift G v) :=
    le_antisymm (Finset.sum_le_sum fun H _ => inc H) (mx h₀)
  refine ⟨v,⟨hv,hv'⟩,mem_iInter.mpr fun H => mem_iInter.mpr fun hH => ?_⟩
  have h := (Finset.sum_eq_sum_iff_of_le (s := Z) (fun J _ => inc J)).mp htotal H hH
  rw [shift_apply kv, eq_div_iff p.ne', mul_comm] at h
  exact h.symm

private lemma quotient_K {v : Price} (hv : v ∈ K) {ι : Type} [Fintype ι]
    {G : Graph} {B : ι → Graph} {f : ∀ i, B i → G} {r : ι → ℕ} (h : G.Blocks B f r) :
    ∑ i, v (B i) ≤ v G := by
  apply transfer (p := fun w => ∑ i, w (B i) ≤ w G)
    (isClosed_le (continuous_finsetSum _ (fun _ _ => continuous_apply _))
      (continuous_apply _)) _ hv
  intro X hX
  unfold point
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.prod X).sum_le (inv_nonneg.mpr X.nonneg)

theorem exists_at (T : Graph) : ∃ V : Valuation, V.val T = T.cap := by
  classical
  obtain ⟨u,hu,hT,hf⟩ := minimum compact (Set.Subset.rfl) stable T initial
    (fun _ hw => (in_box hw T).1)
  let s := K ∩ factors T ∩ {v | v T = T.cap}
  have hs : IsCompact s := (compact.inter_right (closed T)).inter_right
    (isClosed_eq (continuous_apply _) continuous_const)
  have keep (X : Graph) [Nonempty X] : MapsTo (shift X) s s := by
    rintro v ⟨⟨hv,hm⟩,ht⟩
    refine ⟨⟨stable X hv,preserved T X hv hm⟩, ?_⟩
    change shift X v T = T.cap
    rw [shift_apply hv, commute hv, hm,
      mul_div_cancel_right₀ _ (X.pos.trans_le (in_box hv X).1).ne']
    exact ht
  suffices h : (s ∩ ⋂ G, factors G).Nonempty by
    obtain ⟨v,⟨⟨hv,-⟩,ht⟩,hm⟩ := h
    exact ⟨⟨v,in_box hv, fun G => mem_iInter.mp hm G, quotient_K hv⟩,ht⟩
  apply hs.inter_iInter_nonempty factors closed
  intro Z
  induction Z using Finset.induction_on with
  | empty => exact ⟨u,⟨⟨hu,hf⟩,hT⟩,by simp⟩
  | @insert G Z _ ih =>
    let t := s ∩ ⋂ J ∈ Z, factors J
    have ht : IsCompact t := hs.inter_right
      (isClosed_iInter fun J => isClosed_iInter fun _ => closed J)
    have inv (X : Graph) [Nonempty X] : MapsTo (shift X) t t := by
      rintro v ⟨hv,hm⟩
      refine ⟨keep X hv, mem_iInter.mpr fun J => mem_iInter.mpr fun hJ => ?_⟩
      exact preserved J X hv.1.1 (mem_iInter₂.mp hm J hJ)
    obtain ⟨v,hv,mn⟩ := ht.exists_isMinOn ih (continuous_apply G).continuousOn
    obtain ⟨w,⟨hw,hm⟩,-,he⟩ := minimum ht (fun _ h => h.1.1.1) inv G hv mn
    exact ⟨w,hw,by rw [Finset.set_biInter_insert]; exact ⟨he,hm⟩⟩

end
end Valuation
end Shannon
