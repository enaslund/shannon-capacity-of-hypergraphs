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
  role := Seeds.Extra.start false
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

def sevenRows : Fin 10 → List ℕ :=
  ![[63,95,111,119,123,125,126],[5,9,10,18,20],[32],[39,46,51,57,60,101,105,106,114,116],
    [3,6,12,17,24],[64],[75,77,85,86,90,99,102,108,113,120],[127],[71,78,83,89,92],
    [43,45,53,54,58]]

def sevenA (v : ℕ → ℝ) : ℝ :=
  Binary.S V (rowMass v (sevenRows 0)) (rowMass v (sevenRows 7))

def sevenB (v : ℕ → ℝ) : ℝ :=
  Binary.S V (rowMass v (sevenRows 1)) (rowMass v (sevenRows 8) +
    Binary.S V (rowMass v (sevenRows 2)) (rowMass v (sevenRows 3)))

def sevenC (v : ℕ → ℝ) : ℝ :=
  Binary.S V (rowMass v (sevenRows 4)) (rowMass v (sevenRows 9) +
    Binary.S V (rowMass v (sevenRows 5)) (rowMass v (sevenRows 6)))

end Shannon.Schedule
