module

public import Shannon.Balanced

@[expose] public section

/-!
# Ordinary removal and removal after dilation

A common dilation need not distinguish both endpoints. An injective
restriction, or a dilation dividing two, suffices for ordinary removal.
-/

namespace Shannon
open MeasureTheory Finset

variable {d q : ℕ} {E : Set (Torus d)}

/-- The physical plane also works on the undivided torus. -/
theorem removable_plane :
    ∃ E : Set (Torus 2), MeasurableSet E ∧ Reducible E ∧
      volume.real E = (17-6*Real.sqrt 2)/28 := by
  have hm := planeShape.measurable_region planeShape.top
  exact ⟨_,hm.preimage pair_preserves.measurable,
    (planeShape.reducible _).preimage pair_inj (fun e => by rw [← map_add,← map_add,e]),
    (pair_preserves.measureReal_preimage hm.nullMeasurableSet).trans plane_area⟩

lemma Potential.remove {f} (h : Potential q E f) (F : Finset (Torus d))
    (hs : ↑F ⊆ E) (hn : F.Nonempty) :
    ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x+z = y+y → q • x = q • y := by
  obtain ⟨y,hy,hh⟩ := exists_max_image F f hn
  refine ⟨y,hy,fun x hx z hz e => ?_⟩
  exact (h (hs hx) (hs hy) (hs hz) e).2 (by linarith [hh x hx,hh z hz])

/-- A potential leaves precisely the removal problem within each fibre. -/
lemma Potential.reducible_iff {f} (h : Potential q E f) :
    Reducible E ↔ ∀ t, Reducible {x ∈ E | q • x = t} := by
  classical
  refine ⟨fun hr _ F hs => hr F (fun x hx => (hs hx).1),?_⟩
  intro hf F hs hn
  obtain ⟨a,ha,hm⟩ := exists_max_image F f hn
  let S := F.filter fun x => f x = f a ∧ q • x = q • a
  have sub : ↑S ⊆ {x ∈ E | q • x = q • a} := by
    intro x hx
    obtain ⟨hx,_,he⟩ := mem_filter.mp hx
    exact ⟨hs hx,he⟩
  obtain ⟨y,hy,hr⟩ := hf (q • a) S sub ⟨a,mem_filter.mpr ⟨ha,rfl,rfl⟩⟩
  obtain ⟨hy,he,hq⟩ := mem_filter.mp hy
  have same {x z} (hx : x ∈ F) (hz : z ∈ F) (e : x+z=y+y) : x ∈ S := by
    obtain ⟨hl,ht⟩ := h (hs hx) (hs hy) (hs hz) e
    exact mem_filter.mpr ⟨hx,by linarith [hm x hx,hm z hz],
      (ht (by linarith [hm x hx,hm z hz])).trans hq⟩
  exact ⟨y,hy,fun x hx z hz e => hr x (same hx hz e) z
    (same hz hx ((add_comm z x).trans e)) e⟩

theorem Lifts.reducible (h : Lifts q E) {A : Set (Torus d)} (ha : A ⊆ E)
    (hc : q ∣ 2 ∨ A.InjOn (fun x => q • x)) : Reducible A := by
  intro F hF hn
  obtain ⟨y,hy,hh⟩ := h.potential.remove F (hF.trans ha) hn
  refine ⟨y,hy,fun x hx z hz e => ?_⟩
  have hp := hh x hx z hz e
  suffices x+x = y+y from add_left_cancel (this.trans e.symm)
  rcases hc with ⟨k,hk⟩ | hi
  · rw [← two_nsmul,← two_nsmul,hk,mul_comm q,mul_smul,mul_smul,hp]
  · rw [hi (hF hx) (hF hy) hp]

theorem Lifts.half (h : Lifts q E) (hd : 0 < d) (hq : 0 < q)
    (hE : MeasurableSet E) : volume.real E ≤ 1/2 :=
  half_of_grids hd hq hE fun _ _ _ hc => h.on_grid hc

theorem Lifts.odd_measure (h : Lifts q E) (hq : Odd q)
    (hE : MeasurableSet E) : volume.real E ≤ (1/2)^d := by
  obtain ⟨t,s,hs,hv⟩ := sample_grid 2 hE
  have ht : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have e : x+x = y+y := by
      funext i
      simp only [Pi.add_apply,← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
    apply grid_cancel (Nat.coprime_two_right.mpr hq) t
    funext i
    have eq : frac (q • grid t x i) = frac (q • grid t y i) := by
      linarith only [h (hs x hx) (hs y hy) (hs x hx) (grid_ap t e) i]
    simpa using congrArg (fun u : ℝ => (u : UnitAddCircle)) eq
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
  norm_num at hv
  exact hv.trans (by exact_mod_cast ht)

end Shannon

