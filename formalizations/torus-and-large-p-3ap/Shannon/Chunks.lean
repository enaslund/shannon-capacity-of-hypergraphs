module

public import Shannon.Conclusions

@[expose] public section

/-! # Checking the short rows in small groups -/

namespace Shannon

theorem scan_more {p : ℕ → Bool} {k : ℕ} (n : ℕ) (a : scan p k)
    (b : scan (fun i => p (k+i)) n) : scan p (k+n) := by
  rw [scan_iff] at *
  intro i hi
  rcases lt_or_ge i k with h|h
  · exact a i h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  exact b u (by omega)

namespace Row.Register
variable {A : Register} {n k : ℕ}

theorem short_groups (h : scan (A.shortCheck n) (k+1)) (a : 0 < n ∧ 2*k ≤ A.T.n)
    (b : Exact.lt 1 (A.p.L (A.node k)))
    (c : Exact.le (A.p.c*(287/10000)) (A.p.t*A.feePay (-1/2) n)) :
    A.shortChecks n k := by
  simp only [shortChecks,Book.shortScan,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨a,b⟩,h⟩,c⟩

end Row.Register
end Shannon
