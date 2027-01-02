module

public import Corners.Regularity.Edges
public import Corners.Transfer.Sums

/-! # Refining a fixed phase coloring by regularity

The palette records a partition index for each triple of phase colors.
One deleted ordered edge costs at most one original pair, since the two
endpoints determine both coordinates.
-/

@[expose] public section
noncomputable section
namespace Corners.Regularity
open Orbit Finset Transfer Filter
open scoped Classical

variable {A : Set (ℤ × ℤ)} {T M : Type} {n B : ℕ} {b : ℝ}

abbrev Tags (T : Type) := T × T × T
abbrev Label (T : Type) (B : ℕ) := T × (Tags T → Fin B)

/-- These are the three accepted triples one reads off a torus corner. -/
def Safe (A : Set (ℤ × ℤ)) (k : ℤ → T) (P : Test M ℤ) : Prop :=
  ∀ x y z x' y' t, P.ok x y z → P.ok x' y t → P.ok x y' t →
    ∃ r s j, (r,s) ∈ A ∧ (r+j,s) ∈ A ∧ (r,s+j) ∈ A ∧
      k r = k x ∧ k s = k y ∧ k (r+s+j) = k t

variable [Fintype T] {k : ℤ → T}
    {C : Tags T → V n → Fin B} {D : Tags T → Finset (V n × V n)}

def lost (D : Tags T → Finset (V n × V n)) :=
  univ.biUnion fun l => (D l).image recover

def test (A : Set (ℤ × ℤ)) (k : ℤ → T) (C : Tags T → V n → Fin B)
    (D : Tags T → Finset (V n × V n)) : Test (Label T B) ℤ :=
  let label (v : ℤ → V n) (j : ℤ) : Label T B := (k j,fun l => C l (v j))
  ⟨label (X n),label (Y n),label (Z n),fun x y z =>
    ∃ r s, (r,s) ∈ window A n \ lost D ∧ x = label (X n) r ∧ y = label (Y n) s ∧
      z = label (Z n) (r+s)⟩

lemma test_safe (h : ∀ l, Detects (graphAt A n k l) (C l) (D l)) :
    Safe A k (test A k C D) := by
  intro x y z x' y' t hx hy hz
  obtain ⟨a,b,hab,hxa,hyb,_⟩ := hx
  obtain ⟨e,f,hef,_,hyf,htf⟩ := hy
  obtain ⟨u,v,huv,hxu,_,htv⟩ := hz
  let l := (k x,k y,k t)
  have h' {a b : ℤ} {i j : V n} (ha : (a,b) ∈ window A n \ lost D)
      (hm : recover (i,j) = (a,b)) : (i,j) ∉ D l :=
    fun hij => (mem_sdiff.mp ha).2 <| mem_biUnion.mpr ⟨l,mem_univ _,mem_image.mpr ⟨_,hij,hm⟩⟩
  obtain ⟨p,_,_,p',_,_⟩ := three_edges (mem_sdiff.mp hab).1 k l
  obtain ⟨_,_,q,_,_,q'⟩ := three_edges (mem_sdiff.mp hef).1 k l
  obtain ⟨_,r,_,_,r',_⟩ := three_edges (mem_sdiff.mp huv).1 k l
  let val (b : Label T B) := b.2 l
  obtain ⟨i,j,m,hh,hi,hj⟩ := h l (X n a) (Y n b) (X n u) (Z n (u+v)) (Y n f) (Z n (e+f))
    (congrArg val (hxa.symm.trans hxu)) (congrArg val (hyb.symm.trans hyf))
    (congrArg val (htv.symm.trans htf)) (p (congrArg Prod.fst hxa.symm) (congrArg Prod.fst hyb.symm))
    (r (congrArg Prod.fst hxu.symm) (congrArg Prod.fst htv.symm))
    (q (congrArg Prod.fst hyf.symm) (congrArg Prod.fst htf.symm))
    (h' hab p') (h' huv r') (h' hef q')
  exact corner hh hi hj

lemma test_size (A : Set (ℤ × ℤ)) (k : ℤ → T) (C : Tags T → V n → Fin B)
    (D : Tags T → Finset (V n × V n)) :
    (window A n).card ≤ (passes (test A k C D) n).card + (lost D).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  rintro ⟨r,s⟩ h
  rcases em ((r,s) ∈ lost D) with hh|hh
  · exact mem_union_right _ hh
  exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp h).1,r,s,
    mem_sdiff.mpr ⟨h,hh⟩,rfl,rfl,rfl⟩)

lemma cost {ε : ℝ} (he : 0 < ε) (ht : ε * Fintype.card (Tags T) ≤ b/288)
    (h : ∀ l, ((D l).card:ℝ) ≤ 2*ε*(Fintype.card (V n):ℝ)^2) :
    ((lost D).card:ℝ) ≤ b/4 * area n := by
  have hc : (Fintype.card (V n):ℝ) ≤ 6*(2*n+1:ℝ) := by
    simp only [V,Point,Fintype.card_sum,Fintype.card_coe,box_card]
    push_cast
    linarith
  calc
    _ ≤ ∑ l, ((D l).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (card_biUnion_le.trans <| sum_le_sum fun l _ => card_image_le)
    _ ≤ ∑ _l : Tags T, 2*ε*(6*(2*n+1:ℝ))^2 :=
      sum_le_sum fun i _ => (h i).trans (by gcongr)
    _ = (ε * Fintype.card (Tags T)) * (72 * area n) := by
      rw [sum_const,card_univ,nsmul_eq_mul,area]; ring
    _ ≤ b/288 * (72 * area n) := mul_le_mul_of_nonneg_right ht (by have := area_pos n; positivity)
    _ = _ := by ring

theorem refine_colors (k : ℤ → T) (ha : HasDensity A b) (hb : 0 < b) :
    ∃ (B : ℕ) (P : ℕ → Test (Label T B) ℤ), (∀ n, Safe A k (P n)) ∧
      ∀ᶠ n in atTop, b/4 * area n ≤ ((passes (P n) n).card:ℝ) := by
  have : Nonempty T := ⟨k 0⟩
  let ε := min 1 (b/288 / Fintype.card (Tags T))
  have he : 0 < ε := by unfold ε; positivity
  have ht : ε * Fintype.card (Tags T) ≤ b/288 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨B,hB⟩ := palette he (min_le_left _ _)
  choose C D hD hh using fun n l => hB (graphAt A n k l)
  refine ⟨B,fun n => test A k (C n) (D n),fun n => test_safe (hh n),?_⟩
  filter_upwards [many_pairs hb ha] with n hn
  have hv := Nat.cast_le (α := ℝ) |>.mpr (test_size A k (C n) (D n))
  rw [Nat.cast_add] at hv
  linarith [cost he ht (hD n)]

end Corners.Regularity
