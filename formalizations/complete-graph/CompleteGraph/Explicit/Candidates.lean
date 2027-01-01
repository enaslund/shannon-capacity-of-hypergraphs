module

public import CompleteGraph.Explicit.Digits
public import CompleteGraph.Explicit.Log
public import CompleteGraph.Explicit.At26
public import CompleteGraph.Explicit.At60
public import CompleteGraph.Explicit.At150
public import CompleteGraph.Explicit.At450
public import CompleteGraph.Explicit.At2400

@[expose] public section

/-!
# Choosing among the seven logarithmic estimates

Each option uses the same decoder. Taking the minimum preserves
strictness and does not require knowing which estimate wins at a
particular alphabet size.
-/

namespace Shannon.Complete.Trial.Table.Explicit
open Real

def At26.entry : Formula :=
  ⟨24722, 42074323237000, 105507476000, 219904000000000⟩

theorem At26.valid {n : ℕ} (hn : 4 ≤ n) : At26.entry.Valid n := by
  refine ⟨by unfold At26.entry; dsimp; omega,?_⟩
  have h := At26.bound hn (log_lower hn (by norm_num))
  norm_num [entry] at h ⊢
  exact h

def At60.entry : Formula :=
  ⟨24772, 41996005559000, 384393605000, 240988000000000⟩

theorem At60.valid {n : ℕ} (hn : 4 ≤ n) : At60.entry.Valid n := by
  refine ⟨by unfold At60.entry; dsimp; omega,?_⟩
  have h := At60.bound hn (log_lower hn (by norm_num))
  norm_num [entry] at h ⊢
  exact h

def At150.entry : Formula :=
  ⟨24810, 41950011975000, 585021567000, 256392000000000⟩

theorem At150.valid {n : ℕ} (hn : 4 ≤ n) : At150.entry.Valid n := by
  refine ⟨by unfold At150.entry; dsimp; omega,?_⟩
  have h := At150.bound hn (log_lower hn (by norm_num))
  norm_num [entry] at h ⊢
  exact h

def At450.entry : Formula :=
  ⟨24842, 41918518741000, 751280304000, 269218000000000⟩

theorem At450.valid {n : ℕ} (hn : 4 ≤ n) : At450.entry.Valid n := by
  refine ⟨by unfold At450.entry; dsimp; omega,?_⟩
  have h := At450.bound hn (log_lower hn (by norm_num))
  norm_num [entry] at h ⊢
  exact h

def At2400.entry : Formula :=
  ⟨24876, 41892994343000, 918365576000, 282102000000000⟩

theorem At2400.valid {n : ℕ} (hn : 4 ≤ n) : At2400.entry.Valid n := by
  refine ⟨by unfold At2400.entry; dsimp; omega,?_⟩
  have h := At2400.bound hn (log_lower hn (by norm_num))
  norm_num [entry] at h ⊢
  exact h

def Mixed.entry : Formula :=
  ⟨24890, 41883706775000, 992067381000, 287771000000000⟩

theorem Mixed.valid {n : ℕ} (hn : 4 ≤ n) : Mixed.entry.Valid n := by
  refine ⟨by unfold Mixed.entry; dsimp; omega,?_⟩
  have h := Mixed.bound hn (log_lower hn (by norm_num))
  norm_num [entry] at h ⊢
  exact h

def Tail.entry : Formula :=
  ⟨24999, 41852738837631, 1518773872000, 327708000000000⟩

theorem Tail.valid {n : ℕ} (hn : 4 ≤ n) : Tail.entry.Valid n := by
  refine ⟨by unfold Tail.entry; dsimp; omega,?_⟩
  have h := Tail.bound hn (log_lower hn (by norm_num))
  norm_num [entry] at h ⊢
  exact h

def options : List Formula :=
  [At26.entry, At60.entry, At150.entry, At450.entry, At2400.entry, Mixed.entry, Tail.entry]

def bestDigits (n t : ℕ) := options.foldr (fun f z => f.improve n z) t

theorem fold_lt {n t : ℕ} (h : k n < (t:ℝ)/10^15)
    {l : List Formula} (e : ∀ f ∈ l, f.Valid n) :
    k n < (l.foldr (fun f z => f.improve n z) t:ℕ)/((10:ℝ)^15) := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [List.foldr_cons]
    exact Formula.improve_lt (e a (List.mem_cons_self ..))
      (ih (fun f hf => e f (List.mem_cons_of_mem _ hf)))

theorem best_lt {n t : ℕ} (hn : 4 ≤ n) (h : k n < (t:ℝ)/10^15) :
    k n < (bestDigits n t:ℝ)/10^15 := by
  unfold bestDigits
  apply fold_lt h
  simp only [options,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true]
  exact ⟨At26.valid hn, At60.valid hn, At150.valid hn, At450.valid hn, At2400.valid hn,
    Mixed.valid hn, Tail.valid hn⟩

end Shannon.Complete.Trial.Table.Explicit
