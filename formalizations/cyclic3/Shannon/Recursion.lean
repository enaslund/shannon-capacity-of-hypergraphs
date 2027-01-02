module

public import Shannon.Masks

/-!
# The finite parity recursion

The zero child of an even prefix receives a marker of weight 3eδ.
The odd prefix uses the ordinary binary split. Both estimates hold in
the same product of binary alphabets, so they can be iterated together.
-/

@[expose] public section
noncomputable section
namespace Shannon.Parity
open Family

variable {V : Valuation} {δ y z d e : ℝ}

namespace Masks

variable {S : Masks} {b : Bool}

lemma even_step (hd : 0 ≤ d) (he : 0 ≤ e)
    (L : Has V S.board (S.part b false) (3*y)) (R : Has V S.board (S.part b true) (3*z)) :
    Has V (S.prepend d e).board ((S.prepend d e).part b false)
      (3 * V.B (d*y+e*S.delta) (e*z)) := by
  have A := child_value (d := d) (e := e) L 0 hd
  have B := child_value (d := d) (e := e) R 1 he
  have C := extra_value (d := d) V S b he
  have P := A.together C (S.prepend d e).symmetry zero_extra (double_extra 0)
  rw [← V.B_gauge.scale (by norm_num : (0:ℝ) ≤ 3),
    show 3 * (d*y+e*S.delta) = d*(3*y)+e*S.delta*3 by ring,
    show 3 * (e*z) = e*(3*z) by ring]
  apply P.binary B (S.prepend d e).symmetry _ (right_mem (p := false))
  · rintro x u v (h|h) (g|g) k w
    · exact zero_zero h g k w
    · exact single_extra g h k ((S.prepend d e).symmetry.left w)
    · exact single_extra h g k w
    · exact double_extra _ h g k w
  · exact fun x h => h.elim (left_mem x) (extra_mem x)

lemma odd_step (hd : 0 ≤ d) (he : 0 ≤ e)
    (L : Has V S.board (S.part b false) (3*y)) (R : Has V S.board (S.part b true) (3*z)) :
    Has V (S.prepend d e).board ((S.prepend d e).part b true) (3 * V.B (d*z) (e*y)) := by
  have A := child_value (d := d) (e := e) R 0 hd
  have B := child_value (d := d) (e := e) L 1 he
  rw [← V.B_gauge.scale (by norm_num : (0:ℝ) ≤ 3),
    show 3 * (d*z) = d*(3*z) by ring, show 3 * (e*y) = e*(3*y) by ring]
  exact A.binary B (S.prepend d e).symmetry left_mem (right_mem (p := true)) zero_zero

lemma close (S : Masks) (hS : V.val S.G ≤ 1)
    (A : ∀ b, Has V S.board (S.part b false) (3*y)) :
    3 * V.F S.delta y ≤ V.t^4 := by
  have h := (S.root_value V).signed (A false) (A true) S.symmetry
    (S.double_root _) (S.double_root _) S.single_root
  rw [V.A_scale (by norm_num : (0:ℝ) ≤ 3)] at h
  let D := site.graph fun _ => 1
  have e : 3 * V.F S.delta y ≤ V.val (D.prod S.G) := by
    apply h.bound _ id (fun _ _ _ _ _ _ => id)
    intro x _
    change (S.G.mass x.2 : ℝ) ≤ (((1:ℝ).toNNReal * S.G.mass x.2 : NNReal) : ℝ)
    simp
  rw [V.multiply] at e
  refine (e.trans (mul_le_of_le_one_right (V.nonneg _) hS)).trans ?_
  change site.unit V ≤ _
  rw [site, Model.prod_unit]
  exact reuse V

end Masks

/-- A finite realization of a state of the recursion. -/
def FiniteState (V : Valuation) (δ y z : ℝ) : Prop :=
  ∃ S : Masks, S.delta = δ ∧ V.val S.G ≤ 1 ∧
    ∀ b, Has V S.board (S.part b false) (3*y) ∧ Has V S.board (S.part b true) (3*z)

namespace FiniteState

theorem initial (V : Valuation) : FiniteState V 1 (2 * V.B 1 1) (V.F 1 2) := by
  refine ⟨Masks.start, rfl, (V.atom _).le, fun b => ⟨?_,?_⟩⟩
  · exact (even_value V b).embed (fun x => (x,())) (fun _ h => .inl h)
      (fun _ _ _ _ _ _ h => h.1) (fun _ _ => rfl)
  · exact (odd_value V b).embed (fun x => (x,())) (fun _ h => .inl h)
      (fun _ _ _ _ _ _ h => h.1) (fun _ _ => rfl)

lemma nonneg (h : FiniteState V δ y z) : 0 ≤ δ ∧ 0 ≤ y ∧ 0 ≤ z := by
  obtain ⟨S, rfl, _, A⟩ := h
  exact ⟨by unfold Masks.delta; positivity, by linarith [(A false).1.nonneg],
    by linarith [(A false).2.nonneg]⟩

lemma down (h : FiniteState V δ y z) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a : u ≤ y) (b : v ≤ z) : FiniteState V δ u v := by
  obtain ⟨S, hδ, hS, A⟩ := h
  exact ⟨S, hδ, hS, fun j => ⟨(A j).1.down (by positivity) (by linarith),
    (A j).2.down (by positivity) (by linarith)⟩⟩

theorem step (h : FiniteState V δ y z) (hd : 0 ≤ d) (he : 0 ≤ e) (hw : V.B d e ≤ 1) :
    FiniteState V (d*δ) (V.B (d*y+e*δ) (e*z)) (V.B (d*z) (e*y)) := by
  obtain ⟨S, rfl, hS, A⟩ := h
  refine ⟨S.prepend d e, S.delta_next hd, ?_, fun b =>
    ⟨Masks.even_step hd he (A b).1 (A b).2, Masks.odd_step hd he (A b).1 (A b).2⟩⟩
  change V.val (((arms 1).graph ![d,e]).prod S.G) ≤ _
  rw [V.multiply]
  exact (mul_le_of_le_one_right (V.nonneg _) hS).trans hw

theorem bound (h : FiniteState V δ y z) : 3 * V.F δ y ≤ V.t^4 := by
  obtain ⟨S, rfl, hS, A⟩ := h
  exact S.close hS fun b => (A b).1

end FiniteState

theorem one_bit (hd : 0 ≤ d) (he : 0 ≤ e) (hw : V.B d e ≤ 1) :
    3 * V.F d (V.B (2*d*V.B 1 1 + e) (e*V.F 1 2)) ≤ V.t^4 := by
  have h := ((FiniteState.initial V).step hd he hw).bound
  simpa only [mul_one, show d * (2 * V.B 1 1) = 2*d * V.B 1 1 by ring] using h

end Shannon.Parity
