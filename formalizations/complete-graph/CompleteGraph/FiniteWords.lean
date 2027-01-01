module

public import CompleteGraph.UniformLimit
public import Shannon.RateLimit

@[expose] public section

/-!
# The extremal function at finite word lengths

A set of words is independent when every three distinct words have
a coordinate with exactly two equal letters. This section relates
that description to the indexed-code definition of capacity.
-/

noncomputable section
namespace Shannon.Complete
open Filter

variable {n m d : ℕ}

def ExactlyTwo (x y z : Fin n) : Prop :=
  (x = y ∧ y ≠ z) ∨ (y = z ∧ z ≠ x) ∨ (z = x ∧ x ≠ y)

def Independent (A : Finset (Fin d → Fin n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → z ≠ x →
    ∃ i, ExactlyTwo (x i) (y i) (z i)

theorem exactlyTwo_iff {x y z : Fin n} : ExactlyTwo x y z ↔ ¬ K n x y z := by
  unfold ExactlyTwo K
  grind

theorem independent_iff (A : Finset (Fin d → Fin n)) :
    Independent A ↔ IsCode (K n) (fun x : A => x.val) := by
  constructor
  · intro h x y z read
    by_cases e : x = y
    · subst y
      exact ⟨rfl,Subtype.ext (funext fun i => by have := read i; unfold K at this; tauto)⟩
    by_cases f : y = z
    · subst z
      exact ⟨Subtype.ext (funext fun i => by have := read i; unfold K at this; tauto),rfl⟩
    by_cases g : z = x
    · subst z
      exact (e (Subtype.ext (funext fun i => by have := read i; unfold K at this; tauto))).elim
    obtain ⟨i,hi⟩ := h _ x.property _ y.property _ z.property (mt Subtype.ext e)
      (mt Subtype.ext f) (mt Subtype.ext g)
    exact ((exactlyTwo_iff.mp hi) (read i)).elim
  · intro h x hx y hy z hz xy _ _
    by_contra! he
    exact xy (congrArg Subtype.val (h ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ fun i =>
      by simpa only [exactlyTwo_iff,not_not] using he i).1)

def alpha (n d : ℕ) := sSup (codeSizes (K n) d)

theorem sizes_bounded (n d : ℕ) : BddAbove (codeSizes (K n) d) := by
  refine ⟨M₃ d,?_⟩
  rintro _ ⟨ι,f,w,h,rfl⟩
  obtain ⟨_,hf,hu⟩ := transversal h
  exact le_M₃ hf hu

theorem alpha_attained (n d : ℕ) : alpha n d ∈ codeSizes (K n) d := by
  apply Nat.sSup_mem _ (sizes_bounded n d)
  exact ⟨_,Empty,inferInstance,fun i => i.elim,fun i => i.elim,rfl⟩

theorem alpha_le_M₃ (n d : ℕ) : alpha n d ≤ M₃ d := by
  obtain ⟨ι,f,w,h,e⟩ := alpha_attained n d
  obtain ⟨_,hf,hu⟩ := transversal h
  exact e.trans_le (le_M₃ hf hu)

theorem card_le_alpha {ι : Type} [Fintype ι] {w : ι → Fin d → Fin n}
    (h : IsCode (K n) w) : Fintype.card ι ≤ alpha n d :=
  le_csSup (sizes_bounded n d) ⟨ι,inferInstance,w,h,rfl⟩

theorem alpha_greatest (n d : ℕ) :
    IsGreatest {r | ∃ A : Finset (Fin d → Fin n), Independent A ∧ A.card = r} (alpha n d) := by
  constructor
  · obtain ⟨ι,f,w,hw,e⟩ := alpha_attained n d
    refine ⟨Finset.univ.image w,?_,?_⟩
    · intro x hx y hy z hz xy _ _
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz
      by_contra! h
      exact xy (congrArg w (hw i j l fun c =>
        by simpa only [exactlyTwo_iff,not_not] using h c).1)
    · rw [Finset.card_image_of_injective _ (hw.injective diag),Finset.card_univ,e]
  · rintro _ ⟨A,h,rfl⟩
    rw [← Fintype.card_coe]
    exact card_le_alpha ((independent_iff A).mp h)

theorem alpha_mono (h : m ≤ n) (d : ℕ) : alpha m d ≤ alpha n d := by
  obtain ⟨ι,f,w,hw,e⟩ := alpha_attained m d
  rw [e]
  apply card_le_alpha (w := fun i c => Fin.castLE h (w i c))
  intro x y z hi
  exact hw x y z fun c => by
    simpa only [K,(Fin.castLE_injective h).eq_iff, ne_eq] using hi c

def alphaRate (n d : ℕ) : ℝ := (alpha n d:ℝ)^((d:ℝ)⁻¹)

theorem alpha_limit (n : ℕ) [NeZero n] : Tendsto (alphaRate n) atTop (nhds (k n)) :=
  code_rate_tendsto diag

end Shannon.Complete
