module

public import Shannon.Roth
public import Shannon.Lift
public import Shannon.Lists

@[expose] public section

/-!
# A quantitative transfer by balanced words

A common histogram fixes every score sum. Keeping the biggest histogram
class gives the polynomial denominator at each finite length.
-/

namespace Shannon
open Finset MeasureTheory

namespace DirectedOrder
variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}

def hist (w : Fin n → α) (a : α) : Fin (n+1) :=
  ⟨(univ.filter fun i => w i = a).card,Nat.lt_succ_of_le (card_finset_fin_le _)⟩

lemma level_from_hist (r : α → ℕ) (x : Fin n → α) :
    (level r x).val = ∑ a, (hist x a).val * score r a := by
  change ∑ i, score r (x i) = _
  rw [← univ.sum_fiberwise x (fun i => score r (x i))]
  apply sum_congr rfl
  intro a _
  rw [sum_congr (s₂ := univ.filter fun i => x i = a) (g := fun _ => score r a) rfl
    (fun i hi => congrArg (score r) (mem_filter.mp hi).2), sum_const,smul_eq_mul]
  rfl

theorem weighted {H : Weak α} {r : α → ℕ} (ord : DirectedOrder H r)
    (w : α → ℝ) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Fin n → α),
      IsCode H x ∧ (∑ a, w a)^n ≤ (n+1:ℝ)^Fintype.card α * ∑ j, ∏ t, w (x j t) := by
  classical
  let W (x : Fin n → α) := ∏ t, w (x t)
  let M (f : α → Fin (n+1)) := ∑ x : {x : Fin n → α // hist x = f}, W x
  obtain ⟨f,_,hf⟩ := exists_max_image univ M univ_nonempty
  refine ⟨{x : Fin n → α // hist x = f},inferInstance,Subtype.val,?_,?_⟩
  · have l (x : Fin n → α) (hx : hist x = f) :
        (level r x).val = ∑ a, (f a).val * score r a := by
      rw [level_from_hist,hx]
    rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ h
    obtain ⟨a,b⟩ := ord.level_eq (x := x) (y := y) (z := z) h
      ((Fin.ext ((l x hx).trans (l y hy).symm)).le)
      ((Fin.ext ((l z hz).trans (l y hy).symm)).le)
    exact ⟨Subtype.ext a,Subtype.ext b⟩
  have h : (∑ a, w a)^n = ∑ f : α → Fin (n+1), M f := by
    rw [show (∑ a, w a)^n = ∏ _i : Fin n, ∑ a, w a by simp,
      Fintype.prod_sum,← Fintype.sum_fiberwise (hist (n := n) (α := α)) W]
  rw [h]
  simpa only [M,W,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one] using sum_le_sum hf

theorem balanced {H : Weak α} {r : α → ℕ} (ord : DirectedOrder H r) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
      IsCode H w ∧ Fintype.card α ^ n ≤ (n+1)^Fintype.card α * Fintype.card ι := by
  obtain ⟨ι,i,x,hx,h⟩ := ord.weighted (fun _ => 1) n
  refine ⟨ι,i,x,hx,?_⟩
  simp at h
  exact_mod_cast h

end DirectedOrder

variable {m d q : ℕ} [NeZero m] {E : Set (Torus d)}

lemma Lifts.on_grid (h : Lifts q E) (hc : q.Coprime m) (t : Torus d) :
    Reducible (grid (m := m) t ⁻¹' E) := by
  intro s hs hn
  obtain ⟨y,hy,hmax⟩ := exists_max_image s (energy q ∘ grid t) hn
  refine ⟨y,hy,fun x hx z hz he => ?_⟩
  have a := h.potential (hs hx) (hs hy) (hs hz) (grid_ap t he)
  have e := grid_cancel hc t (a.2 (by
    have h₁ := hmax x hx
    have h₂ := hmax z hz
    simp only [Function.comp_apply] at h₁ h₂
    linarith [a.1]))
  rw [e] at he ⊢
  exact (add_left_cancel he).symm

theorem grid_codes (hm : Odd m) (hE : MeasurableSet E)
    (h : ∀ t, Reducible (grid (m := m) t ⁻¹' E)) :
    ∃ k : ℕ, (m:ℝ)^d * volume.real E ≤ k ∧ OrderedList m d k ∧
      ∀ n : ℕ, ∃ S : Set (Fin (n*d) → ZMod m), S.Finite ∧ ThreeAPFree S ∧
        k^n ≤ (n+1)^k * S.ncard := by
  obtain ⟨s,hr,hn⟩ := sample_reducible hE h
  have hl := hr.toList hm le_rfl
  refine ⟨s.card,hn,hl,fun n => ?_⟩
  obtain ⟨w,_,hw⟩ := hl
  have hd : DirectedOrder (fun i j k => w i + w k = w j + w j) Fin.val := hw
  obtain ⟨ι,F,W,hW,hc⟩ := hd.balanced n
  let v (i : ι) (t : Fin (n*d)) := Function.uncurry (fun a => w (W i a)) (finProdFinEquiv.symm t)
  have hv : IsCode (P m) v := by
    intro i j k h
    apply hW
    intro a
    funext b
    simpa only [v,Equiv.symm_apply_apply,Function.uncurry_apply_pair,P,Pi.add_apply] using h (finProdFinEquiv (a,b))
  refine ⟨Set.range v,Set.finite_range _,hv.threeAPFree,?_⟩
  rw [Set.ncard_range_of_injective (hv.injective (P_diag m)),Nat.card_eq_fintype_card]
  simpa using hc

end Shannon
