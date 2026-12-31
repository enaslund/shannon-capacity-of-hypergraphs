module

public import Shannon.ChainRanks

@[expose] public section

/-!
# The outside axes in a rank of words

An upper contains the ones, the exceptional coordinate, and all the
padding. Adjacent uppers share a lower and differ by at most one axis.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
  {j r : ℕ} {a : Fin 3}

omit [Fintype ι] in
private lemma mem_axis {T : Finset ι} {b : ι} : axis b ∈ coordinate T ↔ b ∈ T := by
  constructor
  · intro h
    by_contra p
    have t := h b p
    simp [axis] at t
  · intro h c hc
    simp [axis,show c ≠ b from fun e => hc (e ▸ h)]

def basis (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) :
    Chart (Ambient ι j) (Word ι) where
  I := Axes ι j
  axes := Finset.univ
  e := axis
  p := LinearMap.proj
  U x := (chart j x).2
  dual := by
    intro i _ k _
    change axis k i = _
    by_cases e : i=k <;> simp [axis,e]
  zero := by
    intro x b _ hb v hv
    change axis b ∉ coordinate _ at hb
    exact hv b (mt mem_axis.mpr hb)

private lemma count (hx : x ∈ flags a r) :
    ((basis ι j).axes.filter fun b => (basis ι j).e b ∈ (basis ι j).U x).card = j+2+r+1+1 := by
  let U := Finset.univ.filter fun b => pad j x b ≠ 0
  have eq : ((basis ι j).axes.filter fun b => (basis ι j).e b ∈ (basis ι j).U x) = U := by
    change Finset.univ.filter (fun b => axis b ∈ coordinate U) = U
    ext b; simp [mem_axis]
  rw [eq,← coordinate_rank (ι := Axes ι j)]
  exact ((system ι j r a).dims hx).2.2

private lemma extension {X Y B : Space (ι → F)} {d : ℕ} {T : Finset ι} (eq : Y = coordinate T)
    (hb : Module.finrank F B = d) (hy : Module.finrank F Y = d+1) (hx : B ≤ X) (he : B ≤ Y)
    (i : ι) : ∃ l : ι, Y ≤ adjoin X (axis l) := by
  by_cases h : ∀ b ∈ T, axis b ∈ B
  · have h' : Y ≤ B := by
      rw [eq]
      intro v hv
      have e : ∑ b ∈ T, v b • axis b = v := by
        ext b
        rw [Finset.sum_apply]
        by_cases p : b ∈ T
        · rw [Finset.sum_eq_single_of_mem b p]
          · simp [axis]
          · intro k _ hk; simp [axis,Ne.symm hk]
        · rw [show v b = 0 from hv b p]
          exact Finset.sum_eq_zero fun k hk => by
            simp [axis,show b ≠ k from fun e => p (e ▸ hk)]
      exact e ▸ B.sum_mem (fun b h' => B.smul_mem (v b) (h b h'))
    exact ⟨i,h'.trans (hx.trans (le_adjoin _ _))⟩
  push Not at h
  obtain ⟨b,p,q⟩ := h
  have inc : adjoin B (axis b) ≤ Y := adjoin_le he (by rw [eq]; exact mem_axis.mpr p)
  have r := Submodule.eq_of_le_of_finrank_le inc (by rw [Flags.rank q,hb,hy])
  exact ⟨b,r.ge.trans (sup_le_sup_right hx _)⟩

def outsideSize (ι : Type) [Fintype ι] (r : ℕ) := Fintype.card ι - (r+1)

private lemma apart (ι : Type) [Fintype ι] [DecidableEq ι] (j r : ℕ) (a : Fin 3) :
    Chart.Distinct (words ι) (chart j) (flags a r) := by
  intro x y z hx hy hz e ne le
  let S (x : Word ι) := Finset.univ.filter fun t => pad j x t ≠ 0
  have size {w} (h : w ∈ flags a r) : (S w).card = j+2+r+1+1 := by
    rw [← coordinate_rank (ι := Axes ι j)]
    exact ((system ι j r a).dims h).2.2
  have sub : S y ⊆ S x := by
    intro t ht
    exact mem_axis.mp (le (mem_axis.mpr ht))
  have yx : S y = S x := Finset.eq_of_subset_of_card_le sub (by rw [size hx,size hy])
  have zx : S z = S x := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [size hx,size hz])
    intro t ht
    by_contra h
    have zero {w : Word ι} (v : t ∉ S w) : pad j w t = 0 := by simpa [S] using v
    have ex := zero h
    have ey := zero (fun p => h (sub p))
    have eq := pad_line j e t
    rw [ex,ey] at eq
    exact (Finset.mem_filter.mp ht).2 (by simpa [C3] using eq)
  apply ne
  funext t
  have b : y t ≠ 0 ↔ x t ≠ 0 := by
    simpa [S,pad] using (show Sum.inl t ∈ S y ↔ Sum.inl t ∈ S x by rw [yx])
  have c : z t ≠ 0 ↔ x t ≠ 0 := by
    simpa [S,pad] using (show Sum.inl t ∈ S z ↔ Sum.inl t ∈ S x by rw [zx])
  exact (show ∀ i j k : Fin 3, C3 i j k → (j ≠ 0 ↔ i ≠ 0) → (k ≠ 0 ↔ i ≠ 0) → i=j by
    unfold C3; decide) _ _ _ (e t) b c

theorem scope (ι : Type) [Fintype ι] [DecidableEq ι] (j r : ℕ) (a : Fin 3) :
    Scope (some (outsideSize ι r)) (words ι) (chart j) (flags a r) := by
  intro n e
  cases e
  let C := basis ι j
  refine ⟨⟨fun e => rot e,fun e => swap e⟩,C,⊤,⟨fun _ _ => (top_inf_eq _).symm,
    fun _ _ hi hk => (count hi).trans (count hk).symm,?_⟩,?_,apart ι j r a⟩
  · intro x y z hx hy hz t ne
    have f := system ι j r a
    obtain ⟨h,hb,hy'⟩ : ∃ B : Space (Ambient ι j), Module.finrank F B = j+2+r+1 ∧
        B ≤ (chart j x).2 ∧ B ≤ (chart j y).2 := by
      rcases f.edges hx hy hz t with ⟨rfl,_⟩|u|u
      · contradiction
      · exact ⟨_,(f.dims hy).2.1,u.next,(f.dims hy).1⟩
      · exact ⟨_,(f.dims hx).2.1,(f.dims hx).1,u.rotate.rotate.next⟩
    obtain ⟨b,v⟩ := extension (Y := (chart j y).2) (T := Finset.univ.filter (pad j y · ≠ 0))
      rfl hb (f.dims hy).2.2 hy'.1 hy'.2 (Sum.inr 0)
    exact ⟨b,Finset.mem_univ (α := Axes ι j) _,v⟩
  · intro x hx
    have a := Finset.card_filter_add_card_filter_not (s := C.axes) (fun b => C.e b ∈ C.U x)
    rw [show (C.axes.filter fun b => C.e b ∈ C.U x).card = j+2+r+1+1 from count hx] at a
    have e : C.axes.card = Fintype.card ι + (j+3) := by
      change (Finset.univ : Finset (Axes ι j)).card = _
      simp [Axes]
    have u : C.outside ⊤ x = C.axes.filter fun b => C.e b ∉ C.U x := by
      simp [Chart.outside]
    rw [u,outsideSize]
    omega

end Shannon.Layer.Active.Chain
