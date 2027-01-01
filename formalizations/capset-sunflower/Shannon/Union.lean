module

public import Shannon.Quotient

@[expose] public section

/-!
# Disjoint union in a common context

Splitting each word according to its component string bounds its code
weight by a sum of tensor capacities. This is the slice hypothesis in
the upper half of the finite-family valuation theorem.
-/

namespace Shannon.Tensor

open Slopes Finset Real

variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : ι → Weighted}
  {i j k t : ι} {m : ℕ} {v : ι → ℕ}

def side (i j : ι) (b : Bool) := if b then i else j

/-- One factor is the disjoint union of two others. -/
structure Split (X : ι → Weighted) (i j k : ι) where
  map : ∀ b, (X (side i j b)).Letter → (X k).Letter
  covers : ∀ y, ∃ b x, map b x = y
  projects : ∀ a b c x y z, (X k).H (map a x) (map b y) (map c z) → a = b ∧ b = c
  within : ∀ b x y z, (X (side i j b)).H x y z ↔ (X k).H (map b x) (map b y) (map b z)
  weights : ∀ b x, (X k).mass (map b x) = (X (side i j b)).mass x

omit [DecidableEq ι] [Fintype ι] in
theorem has_split (h : X k = (X i).pair false (X j)) : Nonempty (Split X i j k) := by
  let U := Weighted.pair false (X i) (X j)
  let map : ∀ b, (X (side i j b)).Letter → U.Letter
    | true => Sum.inl
    | false => Sum.inr
  have he : ∃ f : U.Letter → (X k).Letter, Function.Surjective f ∧
      (∀ x y z, U.H x y z ↔ (X k).H (f x) (f y) (f z)) ∧
      (∀ x, U.mass x = (X k).mass (f x)) := by
    rw [h]
    exact ⟨id, Function.surjective_id, fun _ _ _ => Iff.rfl, fun _ => rfl⟩
  obtain ⟨f, hf, hH, hw⟩ := he
  refine ⟨fun b x => f (map b x), ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hf y
    rcases x with x|x
    · exact ⟨true, x, rfl⟩
    · exact ⟨false, x, rfl⟩
  · intro a b c x y z hw
    rw [← hH] at hw
    cases a <;> cases b <;> cases c <;> simp [U, map, Weighted.pair] at hw ⊢
  · intro b x y z
    rw [← hH]
    cases b <;> rfl
  · intro b x
    rw [← hw]
    cases b <;> rfl

def digit (x : Word X (e i)) : (X i).Letter :=
  x i ⟨0, by simp [e]⟩

def letter (x : (X i).Letter) : Word X (e i) := by
  intro a b
  have ha : a = i := by
    by_contra h
    have hb := b.isLt
    simp [e, h] at hb
  subst a
  exact x

omit [Fintype ι] in
theorem weak_digit (x y z : Word X (e i)) :
    weak x y z ↔ (X i).H (digit x) (digit y) (digit z) := by
  refine ⟨fun h => h _ _, ?_⟩
  intro h a b
  have ha : a = i := by
    by_contra h'
    have hb := b.isLt
    simp [e, h'] at hb
  subst a
  have hb : b = ⟨0, by simp [e]⟩ := by
    apply Fin.ext
    have ht := b.isLt
    simp [e] at ht
    exact ht
  rw [hb]
  exact h

theorem weight_digit (x : Word X (e i)) :
    weight X x = ((X i).mass (digit x) : ℝ) := by
  unfold weight
  rw [Fintype.prod_eq_single i]
  · rw [Fintype.prod_eq_single (⟨0, by simp [e]⟩ : Fin (e i i))]
    · rfl
    · intro j hj
      have ht := j.isLt
      simp [e] at ht
      exact (hj (Fin.ext ht)).elim
  · intro a ha
    apply prod_eq_one
    intro b _
    have hb := b.isLt
    simp [e, ha] at hb

namespace Split
variable (D : Split X i j k)

noncomputable def components (v : ι → ℕ) :
    Components X (fun b => v + e (side i j b)) (v + e k) (fun _ => 1) where
  map b x := append (left x) (letter (D.map b (digit (right x))))
  projects a b c x y z h := by
    rw [weak_iff] at h
    simp only [right_append, weak_digit] at h
    exact D.projects _ _ _ _ _ _ h.2
  within b x y z h := by
    rw [weak_iff] at h ⊢
    simp only [left_append, right_append, weak_digit] at h
    rw [weak_digit]
    exact ⟨h.1, (D.within _ _ _ _).mpr h.2⟩
  weights b x := by
    rw [weight_append, weight_digit, one_mul]
    change _ * ((X k).mass (D.map b (digit (right x))) : ℝ) = _
    rw [D.weights, ← weight_digit]
    exact (weight_split x).symm

include D in
theorem lower (hX : Positive X) (z : ι → ℕ) :
    (2 : ℝ) ^ F X (z + e i) + 2 ^ F X (z + e j) ≤ 2 ^ F X (z + e k) := by
  simpa [side] using (D.components z).lower hX (fun _ => le_rfl.trans zero_le_one)

/-- Every word can be unpacked into a component string and a word over
the corresponding varying tensor product. -/
structure Slices (X : ι → Weighted) (i j k : ι) (n : ℕ) where
  map : ∀ σ : Fin n → Bool,
    Word X (∑ c, e (side i j (σ c))) → Fin n → (X k).Letter
  covers : ∀ w, ∃ σ x, map σ x = w
  weak_map : ∀ σ x y z, weak x y z → ∀ c, (X k).H (map σ x c) (map σ y c) (map σ z c)
  weights : ∀ σ x, (∏ c, ((X k).mass (map σ x c) : ℝ)) = weight X x

include D in
theorem slices (n : ℕ) : Nonempty (Slices X i j k n) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ c => Fin.elim0 c, ?_, fun _ _ _ _ _ c => Fin.elim0 c, ?_⟩
    · intro w
      refine ⟨fun _ => true, ?_, funext fun c => Fin.elim0 c⟩
      intro a b
      have h := b.isLt
      simp at h
    · intro σ x
      simp [weight]
  | succ n ih =>
    obtain ⟨S⟩ := ih
    let V := fun (σ : Fin (n + 1) → Bool) => ∑ c, e (side i j (σ c))
    let head := fun (σ : Fin (n + 1) → Bool) => e (side i j (σ 0))
    let tail := fun (σ : Fin (n + 1) → Bool) c => σ (Fin.succ c)
    let W := fun (σ : Fin (n + 1) → Bool) => ∑ c, e (side i j (tail σ c))
    have he (σ : Fin (n + 1) → Bool) : V σ = head σ + W σ := Fin.sum_univ_succ _
    let split := fun σ => Equiv.cast (congrArg (Word X) (he σ))
    refine ⟨fun σ x => Fin.cons (D.map (σ 0) (digit (left (split σ x))))
      (S.map (tail σ) (right (split σ x))), ?_, ?_, ?_⟩
    · intro w
      obtain ⟨a, b, h0⟩ := D.covers (w 0)
      obtain ⟨τ, y, h1⟩ := S.covers (fun c => w c.succ)
      let σ : Fin (n + 1) → Bool := Fin.cons a τ
      have hσ : σ 0 = a := by simp [σ]
      have ht : tail σ = τ := by simp [tail, σ]
      obtain ⟨b, h0⟩ : ∃ b, D.map (σ 0) b = w 0 := by
        rw [hσ]
        exact ⟨b, h0⟩
      obtain ⟨y, h1⟩ : ∃ y, S.map (tail σ) y = fun c => w c.succ := by
        rw [ht]
        exact ⟨y, h1⟩
      refine ⟨σ, (split σ).symm (append (letter b) y), ?_⟩
      simp only [Equiv.apply_symm_apply, left_append, right_append]
      change Fin.cons (α := fun _ : Fin (n + 1) =>
        (X k).Letter) (D.map (σ 0) b) (S.map (tail σ) y) = w
      rw [h0, h1]
      funext c
      refine Fin.cases ?_ ?_ c
      · simp
      · intro j
        simp
    · intro σ x y z h
      have hh : weak (split σ x) (split σ y) (split σ z) := by
        have aux {u v : ι → ℕ} (he : u = v) (x y z : Word X u) (hw : weak x y z) :
            let T := Equiv.cast (congrArg (Word X) he)
            weak (T x) (T y) (T z) := by
          subst v
          exact hw
        exact aux (he σ) x y z h
      rw [weak_iff, weak_digit] at hh
      refine Fin.cases ?_ ?_
      · simpa using (D.within _ _ _ _).mp hh.1
      · intro c
        simpa using S.weak_map (tail σ) _ _ _ hh.2 c
    · intro σ x
      have hm : weight X x = weight X (split σ x) := by
        have aux {u v : ι → ℕ} (he : u = v) (x : Word X u) :
            weight X x = weight X (Equiv.cast (congrArg (Word X) he) x) := by
          subst v
          rfl
        exact aux (he σ) x
      rw [hm, Fin.prod_univ_succ, weight_split]
      change _ = weight X (left (split σ x)) * weight X (right (split σ x))
      rw [weight_digit]
      simp [D.weights, S.weights]

theorem Slices.bound (S : Slices X i j k m) (C : Code X (v + m • e k)) :
    C.mass ≤ ∑ σ : Fin m → Bool, (2 : ℝ) ^ F X (v + ∑ c, e (side i j (σ c))) := by
  classical
  choose f w h using fun r => S.covers (unpack (right (C.word r)))
  let γ := fun σ => {r // f r = σ}
  let V := fun σ : Fin m → Bool => ∑ c, e (side i j (σ c))
  have subset (σ : Fin m → Bool) (r : γ σ) :
      ∃ x, S.map σ x = unpack (right (C.word r.val)) := by
    rcases r with ⟨r, rfl⟩
    exact ⟨w r, h r⟩
  choose x hx using subset
  have fiber (σ : Fin m → Bool) :
      ∃ A : Code X (v + V σ), A.mass = ∑ r : γ σ, weight X (C.word r.val) := by
    let A : Code X (v + V σ) :=
      { Index := γ σ
        word := fun r => append (left (C.word r.val)) (x σ r)
        independent := by
          intro a b c habc
          have h' : weak (C.word a.val) (C.word b.val) (C.word c.val) := by
            rw [weak_iff, weak_unpack, ← hx σ a, ← hx σ b, ← hx σ c]
            change weak _ _ _ at habc
            rw [weak_iff] at habc
            simp only [left_append, right_append] at habc
            exact ⟨habc.1, S.weak_map σ _ _ _ habc.2⟩
          obtain ⟨h1, h2⟩ := C.independent _ _ _ h'
          exact ⟨Subtype.ext h1, Subtype.ext h2⟩ }
    refine ⟨A, ?_⟩
    unfold Code.mass
    apply sum_congr rfl
    intro r _
    change weight X (append _ _) = _
    rw [weight_append, ← S.weights, hx, ← weight_unpack]
    exact (weight_split _).symm
  unfold Code.mass
  rw [← Fintype.sum_fiberwise f]
  apply sum_le_sum
  intro σ _
  obtain ⟨A, hA⟩ := fiber σ
  rw [← hA]
  have bound (u : ι → ℕ) : ∀ R : Code X u, R.mass ≤ (2 : ℝ) ^ F X u := by
    have hb : ∀ R : Code X ((1 : ℕ) • u), R.mass ≤ (2 : ℝ) ^ F X u := by
      intro R
      simpa using mass_bound (by decide : 0 < 1) R
    rwa [one_smul] at hb
  exact bound _ A

include D in
theorem upper (hX : Positive X) {t : ι} (A : (growth X hX).Limit t) :
    A.value k ≤ A.value i + A.value j := by
  apply A.union_upper
  intro z y hy hy'
  obtain ⟨m, hm, h⟩ := rate_witness hX (z + e k) hy hy'
  refine ⟨m, hm, ?_⟩
  rw [smul_add] at h
  obtain ⟨C, hC⟩ := h
  obtain ⟨S⟩ := D.slices m
  exact hC.le.trans (S.bound C)

end Split

theorem union (hX : Positive X) {t : ι} (A : (growth X hX).Limit t)
    (i j k : ι) (h : X k = (X i).pair false (X j)) : A.value k = A.value i + A.value j := by
  obtain ⟨D⟩ := has_split h
  exact le_antisymm (D.upper hX A) (A.union_lower i j k (D.lower hX))

end Shannon.Tensor
