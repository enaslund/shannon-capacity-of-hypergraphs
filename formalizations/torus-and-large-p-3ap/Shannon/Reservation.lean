module

public import Shannon.Reserve
public import Shannon.PairStream

@[expose] public section

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

variable [regime : Policy] (V : Prices)

def testPrice (H : Family) (b : Bool) (x : ℝ) :=
  if b then budget.paired V univ (room H x) else cash V H x

lemma test_mono {H : Family} (hm : Monotone H) (b) : Monotone (testPrice V H b) := by
  intro x y h
  unfold testPrice
  split
  · exact budget.paired_mono V isOpen_univ (room_open _ _) isOpen_univ (room_open _ _)
      Subset.rfl (room_mono hm h)
  exact cash_mono V hm h

lemma test_pos (H b x) : 0 ≤ testPrice V H b x := by
  unfold testPrice
  split
  · exact budget.paired_nonneg V isOpen_univ (room_open _ _)
  exact (cash_bound V H x).1

lemma head_price {K : Set UnitAddCircle} (h : IsOpen K) :
    V.pay full K / V.val full ≤ budget.gain V (head ⁻¹' K) := by
  have he := unroll V (h.prod (isOpen_univ (X := Fork)))
  rw [Budget.prepend _ _ _ h isOpen_univ,pair.free,mul_one] at he
  rwa [show unpack ⁻¹' (K ×ˢ (univ : Set Fork)) = head ⁻¹' K by ext; simp [unpack]] at he

namespace Reserve
variable (e : Reserve) (H : Family) (x : ℝ)

def cover := e.eligible e.p.A e.p.top
def joint := e.cover ∩ e.plane H x
def bottom (b : Bool) := if b then e.p.A else e.p.start (e.Y x)
def roof (b : Bool) := if b then e.p.top else min (e.Y x) e.p.top

def bill (b : Bool) : Stream :=
  if b then common V e.cover (e.joint H x) else single V (e.plane H x)

omit regime in
lemma plane_at : IsOpen (e.plane H x) :=
  (e.plane_open H).preimage (continuous_const.prodMk continuous_id)

omit regime in
lemma from_plane {q} (hq : q ∈ Ioo (e.p.start (e.Y x)) (min (e.Y x) e.p.top)) :
    e.needed H x q ×ˢ (head ⁻¹' e.p.slice q) ⊆ atLetter (e.plane H x) q := by
  intro t ht
  change put (angle q) t.1 t.2 ∈ interior (e.plane H x)
  rw [(e.plane_at H x).interior_eq]
  exact ⟨q,hq,rfl,ht.2,ht.1⟩

omit regime in
lemma from_cover {q} (hq : q ∈ Ioo e.p.A e.p.top) :
    univ ×ˢ (head ⁻¹' e.p.slice q) ⊆ atLetter e.cover q := by
  rintro u ⟨_,hu⟩
  apply atLetter_mem
  have h : Continuous (fun t : ℝ × Fork => (t.1,head t.2.2)) := by fun_prop
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hq),
    (h.continuousAt.eventually (e.p.slice_open.eventually_mem
      (x := (q,head u.2)) hu))] with t ht hh
  exact ⟨_,ht,rfl,hh⟩

lemma charge_le (b : Bool) (h : e.bottom x b ≤ e.roof x b) :
    (e.bill V H x b).pay (e.bottom x b) (e.roof x b) ≤
      2*V.val full*testPrice V (e.tests H) b x := by
  have hp : 0 < V.val full := Box.letter.pos V
  have h₁ : interior (e.plane H x) ⊆ room (e.tests H) x :=
    interior_subset.trans (e.sub_room H x)
  have h₂ : interior (e.joint H x) ⊆ room (e.tests H) x :=
    (interior_mono inter_subset_right).trans h₁
  cases b
  · have hu : min (e.Y x) e.p.top ≤ e.p.start (e.Y x)+2 := by
      unfold Shape.start
      rcases le_total e.p.A (e.Y x-1) with h|h
      · rw [min_eq_left h]; exact (min_le_right _ _).trans e.p.first_range.2.le
      rw [min_eq_right h]; linarith [min_le_left (e.Y x) e.p.top]
    have he : e.plane H x ⊆ e.eligible (e.p.start (e.Y x)) (min (e.Y x) e.p.top) := by
      rintro _ ⟨q,hq,a,b,_⟩; exact ⟨q,hq,a,b⟩
    exact (single_price V (by exact h) hu _ (rep_meas _) (e.compare he)).trans
      (mul_le_mul_of_nonneg_left (budget.mono V isOpen_interior (room_open _ _) h₁) (by positivity))
  have he : e.cover ∪ e.joint H x ⊆ e.eligible (e.p.start e.p.top) (min e.p.top e.p.top) := by
    rw [show e.p.start e.p.top = e.p.A from min_eq_left (by linarith [e.p.first_range.1]),min_self]
    exact union_subset Subset.rfl inter_subset_left
  exact (common_price V (show e.p.A ≤ e.p.top by linarith [e.p.first_range.1])
    e.p.first_range.2.le _ (rep_meas _) (e.compare he)).trans
      (mul_le_mul_of_nonneg_left (budget.paired_mono V isOpen_interior isOpen_interior
        isOpen_univ (room_open _ _) (subset_univ _) h₂) (by positivity))

lemma bill_bound {q : ℝ} (b : Bool) (hq : q ∈ Ioo (e.bottom x b) (min (e.Y x) e.p.top))
    {a : ℝ} (ha : 0 ≤ a)
    (ha₁ : e.Y x-q ≤ 3*e.D → a ≤ testPrice V H b (e.fee x q))
    (ha₂ : 3*e.D < e.Y x-q → a ≤ if b then 2 else 1) :
    a * (2*V.pay full (e.p.slice q)) ≤ 2*V.val full * e.bill V H x b q := by
  have hp : 0 < V.val full := Box.letter.pos V
  have hK := (e.p.slice_at q).preimage head_cont
  have h₁ : q ∈ Ioo (e.p.start (e.Y x)) (min (e.Y x) e.p.top) := by
    refine ⟨?_,hq.2⟩
    cases b
    · exact hq.1
    exact lt_of_le_of_lt (min_le_left _ _) hq.1
  have hb := e.from_plane H x h₁
  suffices a * (V.pay full (e.p.slice q) / V.val full) ≤ e.bill V H x b q by
    field_simp at this
    linarith
  apply (mul_le_mul_of_nonneg_left (head_price V (e.p.slice_at q)) ha).trans
  have ht : room H (e.fee x q) ⊆ e.needed H x q := fun _ h => .inr h
  have hf (h : 3*e.D < e.Y x-q) : e.needed H x q = univ := eq_univ_of_forall fun _ => .inl h
  have ho := e.open_needed H x q
  cases b
  · have h : a ≤ budget.gain V (e.needed H x q) := by
      rcases le_or_gt (e.Y x-q) (3*e.D) with h|h
      · exact (ha₁ h).trans (budget.mono V (room_open _ _) ho ht)
      rw [hf h,budget.free]
      exact ha₂ h
    apply (mul_le_mul_of_nonneg_right h (budget.bounds V hK).1).trans
    rw [← Budget.prod _ _ _ ho hK]
    exact pair.mono V (ho.prod hK) (atLetter_open _ _) hb
  have h : a ≤ budget.paired V univ (e.needed H x q) := by
    rcases le_or_gt (e.Y x-q) (3*e.D) with h|h
    · exact (ha₁ h).trans (budget.paired_mono V isOpen_univ (room_open _ _)
        isOpen_univ ho Subset.rfl ht)
    rw [hf h]
    apply (ha₂ h).trans
    simpa [budget.free V] using budget.paired_same V isOpen_univ
  have hc := e.from_cover (q := q) ⟨hq.1,(lt_min_iff.mp hq.2).2⟩
  have hi : e.needed H x q ×ˢ (head ⁻¹' e.p.slice q) ⊆ atLetter (e.joint H x) q := by
    intro t h
    change put (angle q) t.1 t.2 ∈ interior (e.cover ∩ e.plane H x)
    rw [interior_inter]
    exact ⟨hc ⟨mem_univ _,h.2⟩,hb h⟩
  exact ((mul_le_mul_of_nonneg_right h (budget.bounds V hK).1).trans
    (budget.paired_prod budget V isOpen_univ ho hK)).trans
      (pair.paired_mono V (isOpen_univ.prod hK) (ho.prod hK)
        (atLetter_open _ _) (atLetter_open _ _) hc hi)

lemma bill_extra {q : ℝ} (hq : q ∈ Ioo e.p.A e.p.top) :
    2*V.pay full (e.p.slice q) ≤ 2*V.val full * e.bill V H x true q := by
  have hp : 0 < V.val full := Box.letter.pos V
  have hK := (e.p.slice_at q).preimage head_cont
  have hh := pair.paired_one V (atLetter_open e.cover q) (atLetter_open (e.joint H x) q)
    (isOpen_univ.prod hK) (.inl (e.from_cover hq))
  unfold pair at hh
  rw [Budget.prod _ _ _ isOpen_univ hK,budget.free,one_mul] at hh
  have h := (head_price V (e.p.slice_at q)).trans hh
  rw [div_le_iff₀ hp] at h
  change _ ≤ 2*V.val full * pair.paired V (atLetter e.cover q) (atLetter (e.joint H x) q)
  linarith

end Reserve
end
end Shannon.Row
