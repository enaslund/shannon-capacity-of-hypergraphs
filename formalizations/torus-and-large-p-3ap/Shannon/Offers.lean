module

public import Shannon.ColumnPrice

@[expose] public section

/-!
# Paying for independent subtrees

An offer supplies an open set of suffixes at a specified price.
In a pair only the left subtree needs to know the lift. The same
set on the right can be factored out of the payment.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

namespace Budget

variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [CompactSpace Y]
  (T : Budget X) (U : Budget Y) [regime : Policy] (V : Prices)

lemma paired_prod {A B : Set X} {C : Set Y} (ha : IsOpen A) (hb : IsOpen B) (hc : IsOpen C) :
    T.paired V A B * U.gain V C ≤ (T.pair U).paired V (A ×ˢ C) (B ×ˢ C) := by
  unfold paired
  split
  · rw [prod _ _ _ ha hc,prod _ _ _ hb hc,add_mul]
  unfold both
  rw [mul_assoc,← prod _ _ _ (twins_open ha hb _ _) hc]
  have h : 0 < V.val full := Box.letter.pos V
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq : twins 0 (1/2) (A ×ˢ C) (B ×ˢ C) =
      (fun x : UnitAddCircle × X × Y => ((x.1,x.2.1),x.2.2)) ⁻¹'
        (twins 0 (1/2) A B ×ˢ C) := by
    ext
    simp only [twins,mem_preimage,mem_union,mem_prod]
    tauto
  rw [eq]
  exact unroll _ _ V (by fun_prop) tendsto_id _
    (fun _ => Box.Rearrange.left _ _ _) (fun _ _ => rfl)
    (by intro n; simp only [id,V.prod]; ring) ((twins_open ha hb _ _).prod hc)

lemma paired_affine [IsTopologicalAddGroup X] {a : ℤ} {n : ℕ} (ha : |a| = (2:ℤ)^n)
    (t : X) {E F : Set X} (he : IsOpen E) (hf : IsOpen F) :
    T.paired V E F ≤ T.paired V ((fun x => a • x+t) ⁻¹' E) ((fun x => a • x+t) ⁻¹' F) := by
  unfold paired
  split
  · exact add_le_add (T.affine V ha t he) (T.affine V ha t hf)
  exact T.both_affine V ha t he hf

end Budget

namespace Row
variable [regime : Policy]

def Offer (V : Prices) (a : ℝ) (P : Tree → Prop) :=
  ∃ A : Set Tree, IsOpen A ∧ a ≤ budget.gain V A ∧ ∀ x ∈ A, P x

def TwoOffers (V : Prices) (a : ℝ) (P Q : Tree → Prop) :=
  ∃ A B : Set Tree, IsOpen A ∧ IsOpen B ∧ a ≤ budget.paired V A B ∧
    (∀ x ∈ A, P x) ∧ ∀ x ∈ B, Q x

variable {V : Prices} {a b : ℝ} {P P' Q Q' : Tree → Prop}

lemma Offer.free (h : ∀ x, P x) : Offer V 1 P :=
  ⟨univ,isOpen_univ,(budget.free V).ge,fun x _ => h x⟩

lemma Offer.weaken (h : Offer V a P) (h' : ∀ x, P x → Q x) : Offer V a Q := by
  obtain ⟨E,e,l,k⟩ := h
  exact ⟨E,e,l,fun x hx => h' _ (k _ hx)⟩

lemma Offer.pull (h : Offer V a P) {k : ℤ} {n : ℕ} (hk : |k| = 2^n) (s : Tree) :
    Offer V a (fun Y => P (k • Y+s)) := by
  obtain ⟨E,e,l,t⟩ := h
  exact ⟨_,times_open e k s,l.trans (times_gain V e hk s),fun _ hx => t _ hx⟩

lemma Offer.cash {F : Family} {x : ℝ} (h : a ≤ cash V F x) :
    Offer V a (· ∈ room F x) := ⟨_,room_open _ _,h,fun _ hx => hx⟩

lemma Offer.two (h : Offer V a P) : TwoOffers V (2*a) P P := by
  obtain ⟨A,ho,hl,he⟩ := h
  exact ⟨A,A,ho,ho,(mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
    (budget.paired_same V ho),he,he⟩

lemma TwoOffers.weaken (h : TwoOffers V a P Q)
    (h₁ : ∀ x, P x → P' x) (h₂ : ∀ x, Q x → Q' x) :
    TwoOffers V a P' Q' := by
  obtain ⟨A,B,e,f,l,k,m⟩ := h
  exact ⟨A,B,e,f,l,fun x hx => h₁ _ (k _ hx),fun x hx => h₂ _ (m _ hx)⟩

lemma TwoOffers.pull (h : TwoOffers V a P Q) {k : ℤ} {n : ℕ}
    (hk : |k| = 2^n) (s : Tree) :
    TwoOffers V a (fun Y => P (k • Y+s)) (fun Y => Q (k • Y+s)) := by
  obtain ⟨E,F,e,f,l,t,u⟩ := h
  exact ⟨_,_,times_open e k s,times_open f k s,l.trans (budget.paired_affine V hk s e f),
    fun _ hx => t _ hx,fun _ hx => u _ hx⟩

lemma Offer.pay {E : Set Fork} (he : IsOpen E) (ha : 0 ≤ a)
    (h : Offer V a P) (k : Offer V b Q)
    (t : ∀ x y, P x → Q y → (x,y) ∈ E) : a*b ≤ pair.gain V E := by
  obtain ⟨A,ho,hl,hp⟩ := h
  obtain ⟨B,jo,jl,jp⟩ := k
  exact rectangle V he ho jo (fun x hx y hy => t x y (hp _ hx) (jp _ hy)) ha hl jl

lemma TwoOffers.pay {E F : Set Fork} (he : IsOpen E) (hf : IsOpen F) (ha : 0 ≤ a)
    (h : TwoOffers V a P P') (k : Offer V b Q)
    (t : ∀ x y, P x → Q y → (x,y) ∈ E)
    (u : ∀ x y, P' x → Q y → (x,y) ∈ F) : a*b ≤ pair.paired V E F := by
  obtain ⟨A,B,ao,bo,hl,hp,hr⟩ := h
  obtain ⟨C,co,jl,jp⟩ := k
  apply (mul_le_mul_of_nonneg_left jl ha).trans
  apply (mul_le_mul_of_nonneg_right hl (budget.bounds V co).1).trans
  exact (budget.paired_prod budget V ao bo co).trans (pair.paired_mono V
    (ao.prod co) (bo.prod co) he hf (fun _ hx => t _ _ (hp _ hx.1) (jp _ hx.2))
    (fun _ hx => u _ _ (hr _ hx.1) (jp _ hx.2)))

end Row
end
end Shannon
