module

public import F5Lines.Reading

/-!
# Exactly one marked block

Carry the parity as one extra independent bit. A split of the marks
between two blocks would have multiplicities 2 and 3. Both bits then occur among the three rows
marked together when read at the other block. This contradicts equal
parities.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset

def diagonal (ι : Type) [Fintype ι] : Box :=
  ⟨ι, Flat, fun _ _ _ => rfl, fun _ => 1, fun _ => zero_le_one⟩

theorem Price.diag_eq (V : Price) (ι : Type) [Fintype ι] :
    V.v (diagonal ι) = Fintype.card ι := by
  have h : (diagonal ι).Indep (fun i : ι => i) := fun _ => id
  have e : ∑ i, (diagonal ι).wt i = (Fintype.card ι : ℝ) := by
    change (∑ _ : ι, (1:ℝ)) = _
    simp
  exact le_antisymm ((V.total _).trans_eq e) (e.symm.trans_le (V.code h))

namespace Mark
variable {G : Box} {ι : Type} {m : ℕ}

/-- Local properties used in the outer construction. -/
structure Layer (G : Box) (ι : Type) where
  f : ι → G.A
  hit : ι → Bool
  color : ι → ZMod 2
  neutral : ∀ i, hit i = true → color i = 0
  uniform : ∀ i : Row → ι, G.rel (fun t => f (i t)) → Flat (hit ∘ i) → Flat i
  single : ∀ i : Row → ι, G.rel (fun t => f (i t)) → ones (hit ∘ i) ≠ 1
  pair : ∀ i : Row → ι, G.rel (fun t => f (i t)) → ones (hit ∘ i) = 2 →
    ∃ j k, hit (i j) = false ∧ hit (i k) = false ∧ color (i j) ≠ color (i k)

namespace Layer
variable (L : Layer G ι)

abbrev Part (b : Bool) := {i // L.hit i = b}
abbrev Index (m : ℕ) := Fin (m+1) × L.Part true × (Fin m → L.Part false)

def word (x : L.Index m) : Fin (m+1) → ι :=
  x.1.insertNth (α := fun _ => ι) x.2.1.val (fun j => (x.2.2 j).val)

theorem hit_word (x : L.Index m) (j) : L.hit (L.word x j) = decide (x.1 = j) := by
  induction j using Fin.succAboveCases x.1 with
  | x => simp [word, x.2.1.property]
  | p j => simp [word, (x.2.2 _).property, Ne.symm (x.1.succAbove_ne j)]

theorem word_injective : Function.Injective (L.word (m := m)) := by
  rintro ⟨i, a, v⟩ ⟨j, b, w⟩ h
  have hij := congrArg L.hit (congrFun h j)
  simp only [hit_word, decide_eq_true_eq, decide_true] at hij
  have : i = j := by simpa using hij
  subst j
  have hab := congrFun h i
  simp only [word, Fin.insertNth_apply_same] at hab
  have hv (k) := congrFun h (i.succAbove k)
  simp only [word, Fin.insertNth_apply_succAbove] at hv
  exact Prod.ext rfl (Prod.ext (Subtype.ext hab) (funext fun k => Subtype.ext (hv k)))

def write (x : L.Index m) : (diagonal (ZMod 2) ⊗₅ G.power (m+1)).A :=
  ((∑ j, L.color (L.word x j) : ZMod 2), fun j => L.f (L.word x j))

theorem independent : (diagonal (ZMod 2) ⊗₅ G.power (m+1)).Indep (L.write (m := m)) := by
  intro x h
  let w (a : Fin (m+1)) (t : Row) := L.word (x t) a
  let pos (t : Row) := (x t).1
  let n (a) := ones (L.hit ∘ w a)
  have hn (a) : n a = ∑ i, if pos i = a then 1 else 0 := by
    simp [n, ones, w, hit_word, pos, Bool.toNat]
  have weak (a) : G.rel (fun t => L.f (w a t)) := h.2 a
  have total : ∑ a, n a = 5 := by simp_rw [hn]; rw [sum_comm]; simp
  have two (i : Row) : 2 ≤ n (pos i) := by
    have hi : 1 ≤ n (pos i) := by
      rw [hn]
      simpa using single_le_sum (s := univ)
        (f := fun j => if pos j = pos i then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have he : n (pos i) ≠ 1 := L.single _ (weak _)
    omega
  have all (i j k : Row) (e : pos i ≠ pos j) : pos k = pos i ∨ pos k = pos j := by
    by_contra! h
    have ht : ∑ a ∈ ({pos k, pos i, pos j} : Finset _), n a ≤ 5 :=
      (sum_le_sum_of_subset (subset_univ _)).trans_eq total
    rw [sum_insert (by simp [h]), sum_insert (by simp [e]), sum_singleton] at ht
    have := two i
    have := two j
    have := two k
    omega
  have no_pair (i) : n (pos i) ≠ 2 := by
    intro hn
    obtain ⟨j, k, hj, hk, hneq⟩ := L.pair _ (weak _) hn
    have hj' : pos j ≠ pos i := by simpa [w, hit_word, pos] using hj
    have hk' : pos k ≠ pos i := by simpa [w, hit_word, pos] using hk
    have hjk := (all i j k (Ne.symm hj')).resolve_left hk'
    have he : ∑ a, L.color (w a j) = ∑ a, L.color (w a k) := h.1 j k
    rw [← add_sum_erase _ _ (mem_univ (pos i)), ← add_sum_erase _
      (fun a => L.color (w a k)) (mem_univ (pos i))] at he
    have he' : ∑ a ∈ univ.erase (pos i), L.color (w a j) =
        ∑ a ∈ univ.erase (pos i), L.color (w a k) := by
      refine sum_congr rfl fun a ha => ?_
      by_cases ea : pos j = a
      · rw [L.neutral _ (by simp [w, hit_word, ← ea, pos]),
            L.neutral _ (by simp [w, hit_word, ← ea]; exact hjk)]
      · have hf : Flat (L.hit ∘ w a) := by
          have h0 (t) : L.hit (w a t) = false := by
            rw [show L.hit (w a t) = decide (pos t = a) from L.hit_word _ _]
            apply decide_eq_false
            exact (all i j t (Ne.symm hj')).elim (fun e => e ▸ Ne.symm (mem_erase.mp ha).1)
              (fun e => e ▸ ea)
          exact fun t u => (h0 t).trans (h0 u).symm
        exact congrArg L.color (L.uniform _ (weak a) hf j k)
    rw [he'] at he
    exact hneq (add_right_cancel he)
  have hp : Flat pos := by
    intro i j
    by_contra h
    have ht : ∑ a ∈ ({pos i, pos j} : Finset _), n a ≤ 5 :=
      (sum_le_sum_of_subset (subset_univ _)).trans_eq total
    rw [sum_insert (by simp [h]), sum_singleton] at ht
    have := two i
    have := two j
    have := no_pair i
    have := no_pair j
    omega
  intro i j
  apply L.word_injective
  funext a
  apply L.uniform (w a) (weak a) _ i j
  intro u v
  exact (L.hit_word _ _).trans ((congrArg (fun k => decide (k = a)) (hp u v)).trans
    (L.hit_word _ _).symm)

variable [Fintype ι]

def mass (b : Bool) := ∑ i : L.Part b, G.wt (L.f i.val)

/-- The parity bit costs a single factor of two over the whole product. -/
theorem bound (V : Price) (m : ℕ) :
    ((m:ℝ)+1) * L.mass true * L.mass false ^ m ≤ 2 * V.v G ^ (m+1) := by
  have h := V.code (L.independent (m := m))
  rw [V.prod, V.pow_eq, V.diag_eq, ZMod.card, Nat.cast_ofNat] at h
  refine le_trans ?_ h
  have wt (x : L.Index m) : (diagonal (ZMod 2) ⊗₅ G.power (m+1)).wt (L.write x) =
      G.wt (L.f x.2.1.val) * ∏ j, G.wt (L.f (x.2.2 j).val) := by
    change 1 * (∏ i, G.wt (L.f (L.word x i))) = _
    rw [one_mul, Fin.prod_univ_succAbove _ x.1]
    simp [word]
  simp only [wt, Index, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : L.Part false) => G.wt (L.f i.val))]
  simp [mass, mul_assoc, mul_left_comm]

end Layer
end Mark
end Shannon.Lines
