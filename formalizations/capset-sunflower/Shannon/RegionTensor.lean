module

public import Shannon.Region
public import Shannon.Contacts

@[expose] public section

/-!
# Product regions and auxiliary factors

One may take a product inside a region. In the other direction, a
comparison in a product with an auxiliary factor gives a comparison
in the original region after paying for that factor. The latter rule
keeps a copy of each witnessing letter, so the ambient region need
not itself be a finite alphabet.
-/

noncomputable section
namespace Shannon.Region
open Tensor Target
open scoped NNReal

variable {α β ι : Type} {T : Graph} {V : Global T} {D : Host α} {E : Host β}
  {p : α → Prop} {q : β → Prop} {a b : ℝ}

def prod (D : Host α) (E : Host β) : Host (α × β) :=
  ⟨fun x y z => D.H x.1 y.1 z.1 ∧ E.H x.2 y.2 z.2, fun x => D.w x.1 * E.w x.2⟩

lemma Has.product (A : Has V D p a) (B : Has V E q b) :
    Has V (prod D E) (fun x => p x.1 ∧ q x.2) (a * b) := by
  obtain ⟨ha, X, hx, ⟨F⟩⟩ := A
  obtain ⟨hb, Y, hy, ⟨G⟩⟩ := B
  refine ⟨mul_pos ha hb, Signed.product X Y, ?_,
    ⟨fun x => (F.f x.1, G.f x.2), fun _ => ⟨F.member _, G.member _⟩,
      fun _ _ _ h => ⟨F.lift _ _ _ h.1, G.lift _ _ _ h.2⟩, ?_⟩⟩
  · rw [V.multiply X Y _ rfl]
    exact mul_le_mul hx hy hb.le (V.pos _).le
  · intro x
    change D.w _ * E.w _ = ((X.val.mass x.1 * Y.val.mass x.2 : ℝ≥0) : ℝ)
    rw [F.wt, G.wt, NNReal.coe_mul]

def factor (G : Graph) : Host G.val.Letter :=
  ⟨G.val.H, fun x => G.val.mass x⟩

lemma Has.cancel (G : Graph) {r : α × G.val.Letter → Prop}
    (A : Has V (prod D (factor G)) r a) (mem : ∀ x, r x → p x.1)
    (hd : ∀ x, D.H x x x) (hw : ∀ x, p x → 0 ≤ D.w x) :
    Has V D p (a / V.val G) := by
  obtain ⟨ha, X, hx, ⟨F⟩⟩ := A
  let f (i : X.val.Letter) := (F.f i).1
  have wt (i : X.val.Letter) :
      (D.w (f i)).toNNReal * G.val.mass (F.f i).2 = X.val.mass i := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (hw _ (mem _ (F.member i)))]
    exact F.wt i
  obtain ⟨j, hj⟩ := X.property
  rw [← wt] at hj
  let Y : Graph := ⟨⟨X.val.Letter, fun i j k => D.H (f i) (f j) (f k), fun _ => hd _,
    fun i => (D.w (f i)).toNNReal⟩, j, pos_of_mul_pos_left hj (zero_le)⟩
  refine ⟨div_pos ha (V.pos _), Y, ?_, ⟨f, fun i => mem _ (F.member i), fun _ _ _ h => h, ?_⟩⟩
  · rw [div_le_iff₀ (V.pos G), ← V.multiply Y G (Signed.product Y G) rfl]
    exact hx.trans (V.transport _ _ ⟨fun i => (i, (F.f i).2),
      fun i j k h => F.lift _ _ _ ⟨h.1, h.2⟩, wt⟩)
  · exact fun i => (Real.coe_toNNReal _ (hw _ (mem _ (F.member i)))).symm

/-- A labelled family with an overestimate of its possible readings. -/
structure Pattern (D : Host α) (ι : Type) where
  part : ι → α → Prop
  reads : ι → ι → ι → Bool
  test : ∀ {i j k x y z}, part i x → part j y → part k z → D.H x y z → reads i j k

namespace Pattern
variable {F : Pattern D ι} {l r : List ι}

def Priced (F : Pattern D ι) (V : Global T) (l : List ι) :=
  Has V D (fun x => ∃ i ∈ l, F.part i x)

lemma leaf (F : Pattern D ι) (i : ι) (A : Has V D (F.part i) a) : F.Priced V [i] a :=
  A.weaken fun _ h => ⟨i, by simp, h⟩

def fits (F : Pattern D ι) (s : Bool) (l r : List ι) : Bool :=
  [0, 1].all fun i : Fin 2 => [0, 1].all fun j : Fin 2 => [0, 1].all fun k : Fin 2 =>
    (![l, r] i).all fun u => (![l, r] j).all fun v => (![l, r] k).all fun w =>
      !(F.reads u v w) || if s then i.val + j.val + k.val != 2 else i == j && j == k

lemma Priced.join (A : F.Priced V l a) (B : F.Priced V r b) (s : Bool)
    (h : F.fits s l r) : F.Priced V (l++r) (if s then S V a b else a + b) := by
  have e : (if s then S V a b else a + b) = gate V s a b := by
    cases s
    · rfl
    · exact ordered_value V a b (Has.pos B)
  rw [e]
  refine pair (s := s) A B ?_ ?_ ?_
  · rintro x ⟨u, hu, hx⟩
    exact ⟨u, List.mem_append_left _ hu, hx⟩
  · rintro x ⟨u, hu, hx⟩
    exact ⟨u, List.mem_append_right _ hu, hx⟩
  have label : ∀ i : Fin 2, ∀ x,
      ![fun x => ∃ u ∈ l, F.part u x, fun x => ∃ u ∈ r, F.part u x] i x →
        ∃ u ∈ ![l, r] i, F.part u x := by
    intro i
    fin_cases i <;> exact fun _ e => e
  intro i j k x y z hx hy hz he
  obtain ⟨u, hu, hu'⟩ := label _ _ hx
  obtain ⟨v, hv, hv'⟩ := label _ _ hy
  obtain ⟨w, hw, hw'⟩ := label _ _ hz
  have all : ∀ i : Fin 2, i ∈ [0, 1] := by decide
  simp only [fits, List.all_eq_true] at h
  have t := h i (all _) j (all _) k (all _) _ hu _ hv _ hw
  cases s <;> simpa [split, S2, F.test hu' hv' hw' he] using t

end Pattern
end Shannon.Region
