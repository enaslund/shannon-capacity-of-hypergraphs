module

public import Shannon.Region

@[expose] public section

/-!
# The combinatorics of adaptive signed-edge splits

A mask lists the coordinates carrying the doubled letter. A cell pairs
its mask with an admissible letter. At the positive cells the letter
alternates with mask parity. This leaves a choice of centre cells at
internal nodes. Only when a centre is added must the two child collections
of residual centre masks be disjoint.
-/

namespace Shannon.Edge

open Tensor Target Region

abbrev Mask := Finset ℕ
abbrev Cell := Mask × Fin 3
abbrev Centers := Finset Mask

def bit (m : Mask) (i : ℕ) : Fin 2 := if i ∈ m then 0 else 1
def weak (x y z : Cell) : Prop :=
  Ak 2 x.2 y.2 z.2 ∧ ∀ i, S2 (bit x.1 i) (bit y.1 i) (bit z.1 i)

lemma weak.xy {x y z : Cell} (h : weak x y z) : weak y x z := by
  refine ⟨(show ∀ a b c, Ak 2 a b c → Ak 2 b a c by unfold Ak; decide) _ _ _ h.1,?_⟩
  intro i
  exact (show ∀ a b c, S2 a b c → S2 b a c by unfold S2; decide) _ _ _ (h.2 i)

lemma weak.yz {x y z : Cell} (h : weak x y z) : weak x z y := by
  refine ⟨(show ∀ a b c, Ak 2 a b c → Ak 2 a c b by unfold Ak; decide) _ _ _ h.1,?_⟩
  intro i
  exact (show ∀ a b c, S2 a b c → S2 a c b by unfold S2; decide) _ _ _ (h.2 i)

def Avoid (p q : Cell → Prop) :=
  ∀ x y z, p x → q y → q z → weak x y z → False

def color (s : Bool) (m : Mask) : Fin 3 :=
  if decide (m.card % 2 = 0) = s then 1 else 2

lemma color_ne (s : Bool) (m : Mask) : color s m ≠ 0 := by
  unfold color
  split <;> decide

lemma color_flip (s : Bool) (m : Mask) : color (!s) m ≠ color s m := by
  unfold color
  cases s <;> cases h : decide (m.card % 2 = 0) <;> decide

lemma color_insert (s : Bool) {i : ℕ} {m : Mask} (hi : i ∉ m) :
    color s (insert i m) = color (!s) m := by
  unfold color
  rw [Finset.card_insert_of_notMem hi]
  have he : decide ((m.card+1)%2 = 0) = !decide (m.card%2 = 0) := by
    by_cases h : m.card%2 = 0 <;> by_cases h' : (m.card+1)%2 = 0 <;> simp [h,h'] <;>
      omega
  rw [he]
  cases s <;> cases h : decide (m.card%2 = 0) <;> rfl

def allowed (P : Mask) (s : Bool) (C : Centers) (x : Cell) : Prop :=
  x.1 ⊆ P ∧ ((x.2 = 0 ∧ x.1.Nonempty ∧ x.1 ∈ C) ∨ x.2 = color s x.1)

def extend (i : ℕ) (x : Cell) : Cell := (insert i x.1,x.2)
def first (P : Mask) (s : Bool) (C : Centers) (i : ℕ) (x : Cell) : Prop :=
  ∃ y, allowed P (!s) C y ∧ x = extend i y
def center (i : ℕ) : Cell := ({i},0)
def joined (i : ℕ) (C D : Centers) : Centers :=
  C.image (fun m => insert i m) ∪ D

variable {P : Mask} {i : ℕ} {s : Bool} {C D : Centers}

lemma first_allowed (hi : i ∉ P) {x : Cell} (hx : first P s C i x) :
    allowed (insert i P) s (joined i C D) x := by
  obtain ⟨y,⟨hy,he⟩,rfl⟩ := hx
  refine ⟨Finset.insert_subset_insert i hy,?_⟩
  rcases he with ⟨h,_,hc⟩|h
  · exact .inl ⟨h,Finset.insert_nonempty _ _,Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_,hc,rfl⟩)⟩
  · exact .inr (h.trans (color_insert s (fun hm => hi (hy hm))).symm)

lemma second_allowed {x : Cell} (hx : allowed P s D x) :
    allowed (insert i P) s (joined i C D) x := by
  refine ⟨hx.1.trans (Finset.subset_insert _ _),?_⟩
  rcases hx.2 with ⟨h,h',he⟩|h
  · exact .inl ⟨h,h',Finset.mem_union_right _ he⟩
  · exact .inr h

lemma more_allowed {x : Cell} (hx : allowed P s C x) :
    allowed P s (insert ({i} : Mask) C) x := by
  refine ⟨hx.1,?_⟩
  rcases hx.2 with ⟨h,h',he⟩|h
  · exact .inl ⟨h,h',Finset.mem_insert_of_mem he⟩
  · exact .inr h

lemma center_allowed : allowed (insert i P) s (insert ({i} : Mask) C) (center i) :=
  ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
    .inl ⟨rfl,Finset.singleton_nonempty _,Finset.mem_insert_self _ _⟩⟩

lemma within_first {x y z : Cell} (hx : x.1 ⊆ P) (hy : y.1 ⊆ P) (hz : z.1 ⊆ P)
    (hi : i ∉ P) (h : weak (extend i x) (extend i y) (extend i z)) :
    weak x y z := by
  refine ⟨h.1,fun j => ?_⟩
  by_cases he : j = i
  · subst j
    simp [bit,show i ∉ x.1 from fun t => hi (hx t),show i ∉ y.1 from fun t => hi (hy t),
      show i ∉ z.1 from fun t => hi (hz t),S2]
  · simpa [extend,bit,he] using h.2 j

private lemma no_match {x y z : Cell} (hx : i ∈ x.1)
    (hy : y.1 ⊆ P) (hz : z.1 ⊆ P) (hi : i ∉ P) (h : weak x y z) : False := by
  have h' := h.2 i
  simp [S2,bit,hx,show i ∉ y.1 from fun t => hi (hy t),
    show i ∉ z.1 from fun t => hi (hz t)] at h'

lemma avoid_first (hi : i ∉ P) : Avoid (first P s C i) (allowed P s D) := by
  rintro _ y z ⟨x,_,rfl⟩ hy hz h
  exact no_match (Finset.mem_insert_self _ _) hy.1 hz.1 hi h

lemma avoid_center (hi : i ∉ P) : Avoid (fun x => x = center i) (allowed P s D) := by
  rintro _ y z rfl hy hz h
  exact no_match (Finset.mem_singleton_self _) hy.1 hz.1 hi h

private lemma center_eq {x y : Cell} (h : weak x y (center i)) : x.2 = y.2 :=
  (show ∀ a b, Ak 2 a b 0 → a = b by unfold Ak; decide) _ _ h.1

private lemma only_pivot {x : Cell} (h : weak x (center i) (center i)) :
    x.1 ⊆ ({i} : Mask) := by
  intro j hj
  by_contra hn
  have hn' : j ≠ i := by simpa using hn
  have h' := h.2 j
  simp [S2,bit,hj,center,hn'] at h'

private lemma positive_empty {x : Cell} (h : allowed P s C x) (he : x.2 = 0) :
    x.1.Nonempty := by
  rcases h.2 with h|h
  · exact h.2.1
  · exact (color_ne s _ (h.symm.trans he)).elim

lemma avoid_double_center (hi : i ∉ P) : Avoid (allowed P s D) (fun x => x = center i) := by
  rintro x _ _ hx rfl rfl h
  obtain ⟨j,hj⟩ := positive_empty hx (center_eq h)
  have he := Finset.mem_singleton.mp (only_pivot h hj)
  exact hi (he ▸ hx.1 hj)

private lemma residual {x y : Cell} (hx : x.1 ⊆ P) (hy : y.1 ⊆ P)
    (hi : i ∉ P) (h : weak (extend i x) y (center i)) : x.1 = y.1 := by
  ext j
  by_cases he : j = i
  · subst j
    exact ⟨fun t => (hi (hx t)).elim, fun t => (hi (hy t)).elim⟩
  have h' := h.2 j
  by_cases h₁ : j ∈ x.1 <;> by_cases h₂ : j ∈ y.1 <;>
    simp [S2,bit,extend,center,he,h₁,h₂] at h' ⊢

private lemma cross (hi : i ∉ P) (hd : Disjoint C D) {x y : Cell}
    (hx : allowed P (!s) C x) (hy : allowed P s D y)
    (h : weak (extend i x) y (center i)) : False := by
  have hm := residual hx.1 hy.1 hi h
  have hs : x.2 = y.2 := center_eq (x := extend i x) h
  rcases hx.2 with ⟨ha,_,hc⟩|ha <;> rcases hy.2 with ⟨hb,_,hd'⟩|hb
  · exact Finset.disjoint_left.mp hd hc (hm.symm ▸ hd')
  · exact color_ne s _ (hb.symm.trans (hs.symm.trans ha))
  · exact color_ne (!s) _ (ha.symm.trans (hs.trans hb))
  · rw [hm] at ha
    exact color_flip s _ (ha.symm.trans (hs.trans hb))

lemma avoid_with_center (hi : i ∉ P) (hd : Disjoint C D) :
    Avoid (first P s C i) (fun x => allowed P s D x ∨ x = center i) := by
  rintro _ y z ⟨x,hx,rfl⟩ (hy|rfl) (hz|rfl) h
  · exact no_match (Finset.mem_insert_self _ _) hy.1 hz.1 hi h
  · exact cross hi hd hx hy h
  · exact cross hi hd hx hz h.yz
  · obtain ⟨j,hj⟩ := positive_empty hx (show x.2 = 0 from center_eq (x := extend i x) h)
    have he := Finset.mem_singleton.mp (only_pivot h (Finset.mem_insert_of_mem hj))
    exact hi (he ▸ hx.1 hj)

end Shannon.Edge
