module

public import Shannon.RareChecks.Group0
public import Shannon.RareChecks.Group1
public import Shannon.RareChecks.Group2
public import Shannon.RareChecks.Group3

public section
namespace Shannon.Layer.Active.Rare

lemma checked : ∀ i j k : Bit,
    accepted (read i j) (read i k) (read i (j+k)) = true ∧
    accepted (read i j) (read j k) (read k i) = true := by
  intro i
  obtain ⟨a,b,rfl⟩ := covers i
  have h : validGroup a := by
    fin_cases a
    · exact group0
    · exact group1
    · exact group2
    · exact group3
  exact h b

end Shannon.Layer.Active.Rare
