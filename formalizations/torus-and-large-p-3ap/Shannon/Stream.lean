module

public import Shannon.ReadingPair
public import Shannon.Frame

@[expose] public section

/-!
# Prices of trees and their sections

Put one real-valued function on the possible readings of a coordinate.
We estimate this function on open intervals, so values on the boundaries
of the intervals need never enter a certificate.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet Filter Topology intervalIntegral

structure Stream where
  cost : ℝ → ℝ
  pos : ∀ t, 0 ≤ cost t
  int : ∀ l u, IntervalIntegrable cost volume l u

instance : CoeFun Stream fun _ => ℝ → ℝ := ⟨Stream.cost⟩

namespace Stream
variable (G : Stream)

def pay (l u : ℝ) := ∫ t in l..u, G t
lemma add (l m u) : G.pay l m + G.pay m u = G.pay l u :=
  integral_add_adjacent_intervals (G.int _ _) (G.int _ _)
lemma nonneg {l u} (hl : l ≤ u) : 0 ≤ G.pay l u :=
  integral_nonneg hl fun t _ => G.pos t

lemma bound {f : ℝ → ℝ} {l u} (hl : l ≤ u) (hf : IntervalIntegrable f volume l u)
    (h : ∀ t ∈ Ioo l u, f t ≤ G t) : (∫ t in l..u, f t) ≤ G.pay l u :=
  integral_mono_on_of_le_Ioo hl hf (G.int _ _) h

end Stream

namespace Tree

abbrev Fork := Tree × Tree
abbrev pair := budget.pair budget

def join (x : UnitAddCircle × Fork) := put x.1 x.2.1 x.2.2
@[simp] lemma join_unpack (X : Tree) : join (unpack X) = X := put_head X
@[simp] lemma unpack_join (x : UnitAddCircle × Fork) : unpack (join x) = x := rfl

@[fun_prop] lemma join_cont : Continuous join := by
  apply continuous_pi
  rintro (_|⟨_|_,t⟩)
  · exact continuous_fst
  · exact (continuous_apply t).comp continuous_snd.fst
  · exact (continuous_apply t).comp continuous_snd.snd

lemma join_add (x y : UnitAddCircle × Fork) : join (x+y) = join x + join y := by
  funext l
  rcases l with _|⟨_|_,t⟩ <;> rfl

lemma join_inside {E : Set Tree} {x y z : UnitAddCircle × Fork}
    (h : inside (join ⁻¹' interior E) x y z) : inside E (join x) (join y) (join z) :=
  ⟨interior_subset h.1,interior_subset h.2.1,interior_subset h.2.2.1,
    by rw [←join_add,←join_add,h.2.2.2]⟩

abbrev atLetter (E : Set Tree) (r : ℝ) : Set Fork :=
  Prod.mk (angle r) ⁻¹' (join ⁻¹' interior E)

lemma atLetter_open (E r) : IsOpen (atLetter E r) :=
  Budget.slice_open (isOpen_interior.preimage join_cont) _

lemma atLetter_mem {E : Set Tree} {r : ℝ} {x : Fork}
    (h : ∀ᶠ w : ℝ × Fork in 𝓝 (r,x), put (angle w.1) w.2.1 w.2.2 ∈ E) :
    x ∈ atLetter E r := by
  have ho : IsOpenMap join := by
    intro D hd
    rw [show join '' D = unpack ⁻¹' D by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
      · exact fun h => ⟨_,h,join_unpack x⟩]
    exact hd.preimage unpack_cont
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (ho.image_mem_nhds
    ((angle_open.prodMap (IsOpenMap.id (X := Fork))).image_mem_nhds h)) (by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact hz)

variable [regime : Policy] (V : Prices)

def quote (E : Set Tree) := budget.gain V (interior E)
lemma quote_bounds (E) : quote V E ∈ Icc (0:ℝ) 1 := budget.bounds V isOpen_interior
lemma quote_mono {E F} (h : E ⊆ F) : quote V E ≤ quote V F :=
  budget.mono V isOpen_interior isOpen_interior (interior_mono h)

lemma join_price (E : Set Tree) : pair.withLetter.gain V (join ⁻¹' interior E) ≤ quote V E := by
  apply le_trans (unroll V (isOpen_interior.preimage join_cont))
  have h : unpack ⁻¹' (join ⁻¹' interior E) = interior E := by ext; simp
  rw [h]; exact le_rfl

def single (E : Set Tree) : Stream where
  cost t := pair.gain V (atLetter E t)
  pos _ := (pair.bounds V (atLetter_open _ _)).1
  int := pair.density_int V (isOpen_interior.preimage join_cont)

lemma single_price {E : Set Tree} {l u : ℝ} (hl : l ≤ u) (hu : u ≤ l+2)
    (g : UnitAddCircle → ℝ) (hg : Measurable g)
    (hc : ∀ x y z, inside E x y z → 2*g (head y) ≤ g (head x)+g (head z) ∧
      (g (head x)=g (head y) → head x=head y)) :
    (single V E).pay l u ≤ 2 * V.val full * quote V E := by
  have hr : 0 < V.val full := Box.letter.pos V
  exact (pair.read_band V (isOpen_interior.preimage join_cont) g hg
    (fun _ _ _ h => hc _ _ _ (join_inside h)) hl hu).trans
      (mul_le_mul_of_nonneg_left (join_price V E) (by positivity))

def double (E : Set Tree) (l : ℝ) : Stream where
  cost z := pair.paired V (atLetter E (l+z/2)) (atLetter E (l+z/2+1))
  pos _ := pair.paired_nonneg V (atLetter_open _ _) (atLetter_open _ _)
  int a b := by
    let K := join ⁻¹' interior E
    have hi := pair.pairPrice_int V (K := K) (isOpen_interior.preimage join_cont)
      (l+a/2) (l+b/2)
    have h := hi.comp_add_left l
    rw [add_sub_cancel_left,add_sub_cancel_left] at h
    have he := h.comp_mul_right (c := 2⁻¹)
    rw [div_inv_eq_mul,div_inv_eq_mul,div_mul_cancel₀ _ (by norm_num),
      div_mul_cancel₀ _ (by norm_num)] at he
    simp only [div_eq_mul_inv]
    exact he

lemma double_price {E : Set Tree} (l : ℝ)
    (g : UnitAddCircle → ℝ) (hg : Measurable g)
    (hc : ∀ x y z, inside E x y z → 2*g (head y) ≤ g (head x)+g (head z) ∧
      (g (head x)=g (head y) → (2:ℕ) • head x=(2:ℕ) • head y))
    (hv : ∀ t ∈ Ioo l (l+1), g (angle t) = 2*(t-l) ∧ g (angle (t+1)) = 2*(t-l)) :
    (double V E l).pay 0 2 ≤ 4 * V.val full * quote V E := by
  have hr : 0 < V.val full := Box.letter.pos V
  let K := join ⁻¹' interior E
  have h := (pair.pair_read V (K := K) (isOpen_interior.preimage join_cont) g hg l
    (fun _ _ _ h => hc _ _ _ (join_inside h)) hv).trans
      (mul_le_mul_of_nonneg_left (join_price V E) (by positivity))
  change (∫ t in (0:ℝ)..2, pair.pairPrice V K (l+t/2)) ≤ _
  rw [integral_comp_div (fun x => pair.pairPrice V K (l+x)) (by norm_num),smul_eq_mul,
    integral_comp_add_left,zero_div,add_zero,div_self (by norm_num)]
  linarith

end Tree
end
end Shannon
