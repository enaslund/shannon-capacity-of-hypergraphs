module

public import Shannon.Marked
public import Shannon.Seeds

@[expose] public section

/-!
# Physical signed and four-role inputs to a schedule
-/

noncomputable section
namespace Shannon.Schedule
open Tensor (Model Global Graph)

def shell : Model (Fin 4) := ⟨Seeds.H, fun _ => Or.inl ⟨rfl,rfl⟩⟩

def marked (a e d : ℝ) : Base (Fin 4) where
  M := shell
  w := ![a,e,d,d]
  role := ![0,1,1,2]
  project := by
    change ∀ i j k : Fin 4, Seeds.H i j k → Ak 2 _ _ _
    unfold Seeds.H Ak
    decide +kernel

def basic (a b c : ℝ) : Base (Fin 3) where
  M := Target.signed
  w := ![a,b,c]
  role := id
  project := fun _ _ _ => id

variable {T : Graph} (V : Global T)

def signedCost (a b c : ℝ) := Target.signed.price V ![a,b,c]
def shellCost (a e d : ℝ) := shell.price V ![a,e,d,d]
def weight (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range 7, if m.testBit j then 1 else v j

def rowMass (v : ℕ → ℝ) (ms : List ℕ) : ℝ := (ms.map (weight v)).sum

end Shannon.Schedule
