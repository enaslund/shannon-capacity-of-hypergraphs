module

public import Shannon.RegionNode

@[expose] public section

/-!
# Odd and nonempty even masks

An ordered site has one present letter and a ternary site has two.
The absent letter always has weight one. We work with a common set of
positions for both prices, so the two recursions may eliminate the
positions in different orders. Only the restriction to the finite set
of active positions needs to be paid for.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region
open scoped NNReal

abbrev Digit := Fin 3
abbrev Word := ℕ → Digit
abbrev Mask := Finset ℕ

structure Site where
  trit : Bool
  weight : ℝ
  pos : 0 < weight

abbrev Board := ℕ → Site

def bit (a : Digit) : Fin 2 := if a = 2 then 1 else 0

def Site.reads (t : Bool) (a b c : Digit) :=
  if t then C3 a b c else S2 (bit a) (bit b) (bit c)

def Site.mass (s : Site) (a : Digit) : ℝ := if a = 2 then 1 else s.weight
def Site.total (s : Site) := if s.trit then 2*s.weight else s.weight

lemma Site.positive (s : Site) : 0 < s.total := by
  have := s.pos
  unfold total
  split <;> positivity

def Site.fee {T} (s : Site) (V : Global T) :=
  if s.trit then K V s.weight s.weight 1 else S V s.weight 1

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {x y z : Word}

def arena (D : Board) (J : Mask) : Host Word :=
  ⟨fun x y z => ∀ i, Site.reads (D i).trit (x i) (y i) (z i),
    fun x => ∏ i ∈ J, (D i).mass (x i)⟩

lemma refl (D : Board) (J : Mask) (x : Word) : (arena D J).H x x x :=
  fun i => (by unfold Site.reads C3 S2 bit; decide :
    ∀ t d, Site.reads t d d d) _ _

def Good (D : Board) (J : Mask) (x : Word) : Prop :=
  ∀ i, x i ≠ 2 → i ∈ J ∧ (x i = 0 ∨ (D i).trit)

def mask (J : Mask) (x : Word) : Mask := J.filter (fun i => x i ≠ 2)

def kind (m : Mask) : Digit :=
  if m = ∅ then 0 else if m.card % 2 = 1 then 1 else 2

def part (D : Board) (J : Mask) (i : Digit) (x : Word) :=
  Good D J x ∧ kind (mask J x) = i

def bill (V : Global T) (D : Board) (J : Mask) := ∏ i ∈ J, (D i).fee V

lemma projected {t a b c} (h : Site.reads t a b c) : S2 (bit a) (bit b) (bit c) :=
  (by unfold Site.reads C3 S2 bit; decide :
    ∀ t a b c, Site.reads t a b c → S2 (bit a) (bit b) (bit c)) _ _ _ _ h

lemma same_mask (h : (arena D J).H x y z) (he : mask J x = ∅) :
    mask J y = mask J z := by
  ext i
  by_cases hi : i ∈ J
  · have hx : x i = 2 := by
      by_contra hn
      exact Finset.notMem_empty i (he ▸ (show i ∈ mask J x from Finset.mem_filter.mpr ⟨hi, hn⟩))
    have e := projected (h i)
    rw [hx] at e
    simpa only [mask, Finset.mem_filter, hi, true_and] using
      (show ∀ a b, S2 (bit 2) (bit a) (bit b) → (a ≠ 2 ↔ b ≠ 2) by
        unfold S2 bit; decide) _ _ e
  · simp [mask,hi]

lemma signs {i j k} (a : part D J i x) (b : part D J j y) (c : part D J k z)
    (h : (arena D J).H x y z) : Ak 2 i j k := by
  have spin : ∀ {x y z}, (arena D J).H x y z → (arena D J).H y z x := by
    intro u v w e l
    exact (by unfold Site.reads C3 S2 bit; decide :
      ∀ t a b c, Site.reads t a b c → Site.reads t b c a) _ _ _ _ (e l)
  have empty : ∀ {m}, kind m = 0 → m = ∅ := by
    intro m e
    by_contra hn
    simp only [kind,ite_eq_right hn] at e
    split at e <;> contradiction
  rw [← a.2,← b.2,← c.2]
  by_cases hx : kind (mask J x) = 0
  · exact Or.inr (Or.inr (Or.inl ⟨hx,congrArg kind (same_mask h (empty hx))⟩))
  by_cases hy : kind (mask J y) = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy,congrArg kind (same_mask (spin h) (empty hy)).symm⟩)))
  by_cases hz : kind (mask J z) = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hz,congrArg kind (same_mask (spin (spin h)) (empty hz))⟩)))
  exact Or.inr (Or.inl ⟨hx,hy,hz⟩)

lemma center (V : Global T) (D : Board) (J : Mask) : Has V (arena D J) (part D J 0) 1 := by
  apply point (x := fun _ => 2) _ zero_lt_one
  · simp [arena,Site.mass]
  · simp [part,Good,mask,kind]

private lemma siteGraph (V : Global T) (s : Site) :
    ∃ (G : Graph) (f : Digit → G.val.Letter), V.val G = s.fee V ∧
      (∀ a b c, G.val.H (f a) (f b) (f c) → Site.reads s.trit a b c) ∧
      ∀ a, (G.val.mass (f a) : ℝ) = s.mass a := by
  have hw := s.pos
  unfold Site.fee
  split
  next ht =>
    rw [K,ternary.eq V (show ∃ i, 0 < ![s.weight,s.weight,(1 : ℝ)] i from ⟨2,zero_lt_one⟩)]
    refine ⟨_,id,rfl,?_,?_⟩
    · intro a b c h
      rw [Site.reads,ite_eq_left ht]
      exact h
    · intro a
      change ((![s.weight,s.weight,(1 : ℝ)] a).toNNReal : ℝ) = _
      fin_cases a <;> simp [Site.mass,Real.coe_toNNReal _ hw.le]
  next ht =>
    rw [S,ordered.eq V (show ∃ i, 0 < ![s.weight,(1 : ℝ)] i from ⟨1,zero_lt_one⟩)]
    refine ⟨_,bit,rfl,?_,?_⟩
    · intro a b c h
      rw [Site.reads,ite_eq_right ht]
      exact h
    · intro a
      change ((![s.weight,(1 : ℝ)] (bit a)).toNNReal : ℝ) = _
      fin_cases a <;> simp [bit,Site.mass,Real.coe_toNNReal _ hw.le]

lemma fee_pos (V : Global T) (s : Site) : 0 < s.fee V := by
  obtain ⟨G,_,e,_⟩ := siteGraph V s
  exact e ▸ V.pos G

private lemma realize (V : Global T) (D : Board) (J : Mask) :
    ∃ (G : Graph) (f : Word → G.val.Letter), V.val G = bill V D J ∧
      (∀ x y z, G.val.H (f x) (f y) (f z) →
        ∀ i ∈ J, Site.reads (D i).trit (x i) (y i) (z i)) ∧
      ∀ x, (G.val.mass (f x) : ℝ) = (arena D J).w x := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨Binary.atom 1 zero_lt_one,fun _ => (),?_,by simp,?_⟩
    · simp [Binary.atom_price,bill]
    · intro x
      change (((1 : ℝ).toNNReal) : ℝ) = _
      simp [arena]
  | @insert i J hi ih =>
    obtain ⟨A,f,ha,ra,wa⟩ := siteGraph V (D i)
    obtain ⟨B,g,hb,rb,wb⟩ := ih
    refine ⟨Signed.product A B,fun x => (f (x i),g x),?_,?_,?_⟩
    · rw [V.multiply A B _ rfl,ha,hb]
      simp only [bill,Finset.prod_insert hi]
    · intro x y z h j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ra _ _ _ h.1
      exact rb _ _ _ h.2 j hj
    · intro x
      change ((A.val.mass (f (x i)) * B.val.mass (g x) : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_mul,wa,wb]
      simp only [arena,Finset.prod_insert hi]

lemma bound {r : ℝ} {p : Word → Prop} (a : Has V (arena D J) p r)
    (hp : ∀ x, p x → Good D J x) : r ≤ bill V D J := by
  obtain ⟨G,f,hg,rel,wt⟩ := realize V D J
  rw [← hg]
  refine a.bound G f ?_ (fun x _ => wt x)
  intro x y z hx hy hz h i
  by_cases hi : i ∈ J
  · exact rel _ _ _ h i hi
  have e : ∀ w, p w → w i = 2 := fun w hw => by
    by_contra hn
    exact hi (hp w hw i hn).1
  rw [e y hy,e z hz,← e x hx]
  exact refl D J x i

lemma close {a b : ℝ} (X : Has V (arena D J) (part D J 1) a)
    (Y : Has V (arena D J) (part D J 2) b) : A V 1 a b ≤ bill V D J := by
  refine bound (p := Good D J) (combine _ (refl D J) signed (P := part D J)
      (w := ![1,a,b]) ?_ (fun _ _ h => h.1) (fun _ _ _ _ _ _ => signs)) (fun _ h => h)
  intro i
  fin_cases i
  · exact center V D J
  · exact X
  · exact Y

end Shannon.Parity
