module

public import Shannon.FlowerLetters

@[expose] public section

/-!
# Quotients on masks of doubled positions

Three masks read weakly when the unions of their three pairs coincide.
We keep each support as a list. A projection test at a node must succeed
for every choice of preimages, including repeated occurrences.
-/

noncomputable section
namespace Shannon.Flower.Mask
open Tensor Region Target

def Reads (x y z : ℕ) : Prop := x ||| y = y ||| z ∧ y ||| z = z ||| x

instance (x y z) : Decidable (Reads x y z) := by unfold Reads; infer_instance

lemma Reads.rot {x y z} (h : Reads x y z) : Reads y z x := ⟨h.2, (h.1.trans h.2).symm⟩

lemma Reads.swap {x y z} (h : Reads x y z) : Reads x z y := by
  simpa only [Reads, Nat.or_comm x z, Nat.or_comm z y, Nat.or_comm y x] using
    (show z ||| x = y ||| z ∧ y ||| z = x ||| y from ⟨h.2.symm, h.1.symm⟩)

lemma Reads.mask {x y z} (h : Reads x y z) (t : ℕ) :
    Reads (x &&& t) (y &&& t) (z &&& t) := by
  simp only [Reads, ← Nat.and_or_distrib_right, h.1, h.2, and_self]

def host (w : ℕ → ℝ) : Host ℕ := ⟨Reads, w⟩

variable {T : Graph} {V : Global T} {w : ℕ → ℝ} {a b c : ℝ} {l r s : List ℕ}

def Pay (V : Global T) (w : ℕ → ℝ) (l : List ℕ) (a : ℝ) :=
  Has V (host w) (fun x => x ∈ l) a

lemma Pay.pos (h : Pay V w l a) : 0 < a := Has.pos h

lemma Pay.lower (h : Pay V w l a) (hb : 0 < b) (he : b ≤ a) : Pay V w l b := by
  obtain ⟨_, X, hX, F⟩ := h
  exact ⟨hb, X, he.trans hX, F⟩

lemma single (V : Global T) {x : ℕ} (hx : 0 < w x) : Pay V w [x] (w x) :=
  Region.point (by simp) hx rfl

def Independent (l : List ℕ) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, Reads x y z → x = y ∧ y = z

instance (l) : Decidable (Independent l) := by unfold Independent; infer_instance

/-- An ordered split excludes one letter on the first side and two on
the second side. A sum excludes both orientations. -/
def Avoid (l r : List ℕ) := ∀ x ∈ l, ∀ y ∈ r, ∀ z ∈ r, ¬Reads x y z

instance (l r) : Decidable (Avoid l r) := by unfold Avoid; infer_instance

private lemma mix (hl : Avoid l r) (i j k : Fin 2) (x y z : ℕ)
    (hx : x ∈ ![l, r] i) (hy : y ∈ ![l, r] j)
    (hz : z ∈ ![l, r] k) (h : Reads x y z) : S2 i j k := by
  intro e
  have ban : ∀ i j k : Fin 2, i.val + j.val + k.val = 2 →
      (i = 0 ∧ j = 1 ∧ k = 1) ∨ (j = 0 ∧ k = 1 ∧ i = 1) ∨ (k = 0 ∧ i = 1 ∧ j = 1) := by decide
  rcases ban i j k e with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩
  · exact hl _ hx _ hy _ hz h
  · exact hl _ hy _ hz _ hx h.rot
  · exact hl _ hz _ hx _ hy h.rot.rot

private lemma pair (t : Bool) (u : Pay V w l a) (v : Pay V w r b)
    (hl : Avoid l r) (hr : t = false → Avoid r l) :
    Pay V w (l ++ r) (gate V t a b) := by
  apply Region.pair u v (fun _ hx => List.mem_append.mpr (.inl hx))
    (fun _ hx => List.mem_append.mpr (.inr hx))
  intro i j k x y z hx hy hz h
  have get {d : Fin 2} {m} (hm : ![fun x => x ∈ l, fun x => x ∈ r] d m) :
      m ∈ ![l, r] d := by
    fin_cases d <;> exact hm
  have p := mix hl i j k x y z (get hx) (get hy) (get hz) h
  cases t
  · let f : Fin 2 → Fin 2 := ![1, 0]
    have rev {d : Fin 2} {m} (hm : ![fun x => x ∈ l, fun x => x ∈ r] d m) :
        m ∈ ![r, l] (f d) := by
      fin_cases d <;> exact hm
    have q := mix (hr rfl) (f i) (f j) (f k) x y z (rev hx) (rev hy) (rev hz) h
    exact (show ∀ a b c, S2 a b c → S2 (f a) (f b) (f c) → a = b ∧ b = c by
      unfold f S2; decide) i j k p q
  · exact p

lemma Pay.ord (u : Pay V w l a) (v : Pay V w r b) (hl : Avoid l r) :
    Pay V w (l ++ r) (S V a b) := by
  rw [ordered_value _ _ _ v.pos]
  exact pair true u v hl (by simp)

lemma Pay.sum (u : Pay V w l a) (v : Pay V w r b) (h : Avoid l r ∧ Avoid r l) :
    Pay V w (l ++ r) (a + b) := pair false u v h.1 (fun _ => h.2)

/-- A quotient on any number of child supports. -/
theorem node {ι : Type} [Fintype ι] [Nonempty ι] (M : Model ι)
    (L : ι → List ℕ) (p : ι → ℝ) (hp : ∀ i, Pay V w (L i) (p i))
    (sub : ∀ i, ∀ x ∈ L i, x ∈ l)
    (test : ∀ i j k, ∀ x ∈ L i, ∀ y ∈ L j, ∀ z ∈ L k, Reads x y z → M.H i j k) :
    Pay V w l (M.price V p) := by
  exact Region.combine (host w) (fun _ => ⟨rfl, rfl⟩) M
    (P := fun i x => x ∈ L i) hp sub
    (fun i j k x y z hx hy hz => test i j k x hx y hy z hz)

/-- An independent list contributes the sum of its word weights. -/
lemma row (V : Global T) (hw : ∀ i, 0 < w i) (hl : Independent l) :
    Pay V w l (l.map w).sum := by
  induction l with
  | nil => exact (hl.1 rfl).elim
  | cons x l ih =>
    have u := single V (hw x)
    by_cases h : l = []
    · subst l
      simpa using u
    obtain ⟨_, nd, test⟩ := hl
    obtain ⟨hx, nd⟩ := List.nodup_cons.mp nd
    have sub : ∀ {a}, a ∈ l → a ∈ x :: l := fun {_} => List.mem_cons_of_mem _
    have v := ih ⟨h, nd, fun _ ha _ hb _ hc => test _ (sub ha) _ (sub hb) _ (sub hc)⟩
    refine u.sum v ⟨?_, ?_⟩
    · intro a ha b hb c hc e
      obtain rfl := List.mem_singleton.mp ha
      exact hx ((test _ (by simp) _ (sub hb) _ (sub hc) e).1.symm ▸ hb)
    · intro a ha b hb c hc e
      obtain rfl := List.mem_singleton.mp hb
      obtain rfl := List.mem_singleton.mp hc
      exact hx ((test _ (sub ha) _ (by simp) _ (by simp) e).1 ▸ ha)

def Separate (l r s : List ℕ) :=
  Avoid r l ∧ Avoid s l ∧ ∀ x ∈ l, ∀ y ∈ r, ∀ z ∈ s, ¬Reads x y z

instance (l r s) : Decidable (Separate l r s) := by unfold Separate; infer_instance

lemma empty_center (h : (∀ y ∈ r, y ≠ 0) ∧ (∀ z ∈ s, z ≠ 0) ∧ ∀ y ∈ r, y ∉ s) :
    Separate [0] r s := by
  unfold Separate Avoid
  simp only [List.mem_singleton, forall_eq]
  refine ⟨fun y hy e => h.1 y hy ?_, fun z hz e => h.2.1 z hz ?_, ?_⟩
  · simpa only [Nat.or_zero, Nat.zero_or] using e.1
  · simpa only [Nat.or_zero, Nat.zero_or] using e.1
  · intro y hy z hz e
    have he : y = z := by simpa only [Nat.or_zero, Nat.zero_or] using e.1.trans e.2
    exact h.2.2 _ hy (he.symm ▸ hz)

private lemma signed_ok (h : Separate l r s) (i j k : Fin 3)
    (x : ℕ) (hx : x ∈ ![l, r, s] i) (y : ℕ) (hy : y ∈ ![l, r, s] j)
    (z : ℕ) (hz : z ∈ ![l, r, s] k) (e : Reads x y z) : Ak 2 i j k := by
  have center {u v f : ℕ} {a b : Fin 3} (hu : u ∈ l) (hv : v ∈ ![l, r, s] a)
      (hf : f ∈ ![l, r, s] b) (p : Reads u v f) : a = b := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (h.1 _ hf _ hu _ hv p.rot.rot).elim
    · exact (h.2.1 _ hf _ hu _ hv p.rot.rot).elim
    · exact (h.1 _ hv _ hf _ hu p.rot).elim
    · rfl
    · exact (h.2.2 _ hu _ hv _ hf p).elim
    · exact (h.2.1 _ hv _ hf _ hu p.rot).elim
    · exact (h.2.2 _ hu _ hf _ hv p.swap).elim
    · rfl
  by_cases hi : i = 0
  · subst i
    exact Or.inr (Or.inr (.inl ⟨rfl, center hx hy hz e⟩))
  by_cases hj : j = 0
  · subst j
    exact Or.inr (Or.inr (.inr (.inl ⟨rfl, (center hy hz hx e.rot).symm⟩)))
  by_cases hk : k = 0
  · subst k
    exact Or.inr (Or.inr (.inr (.inr ⟨rfl, center hz hx hy e.rot.rot⟩)))
  exact Or.inr (.inl ⟨hi, hj, hk⟩)

lemma Pay.signed (u : Pay V w l a) (v : Pay V w r b) (q : Pay V w s c)
    (h : Separate l r s) : Pay V w (l ++ r ++ s) (A V a b c) := by
  refine node Target.signed ![l, r, s] ![a, b, c] ?_ ?_ (signed_ok h)
  · intro i
    fin_cases i
    · exact u
    · exact v
    · exact q
  · intro i
    fin_cases i <;> simp <;> grind

end Shannon.Flower.Mask
