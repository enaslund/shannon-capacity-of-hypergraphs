module

public import F7AP.Progressions

/-!
# The quartic on ten coordinates

Write a block as (u,v,w,s) in dimensions (4,3,2,1). The leading
coefficient on a line is q(Q(du)). When it vanishes, the next three
successive tests are N(dv), q(dw) and ds.
-/

@[expose] public section
namespace Shannon.Five

def q (a : P) := a.1^2 + a.2^2
def bil (a b : P) := 2 * (a.1*b.1 + a.2*b.2)
def Q (u : U) : P := (q u.1, q u.2)
def pol (a b : U) : P := (bil a.1 b.1, bil a.2 b.2)
def N (v : T) := v.1^3 + 2*v.2.1^3 + 4*v.2.2^3 - 6*v.1*v.2.1*v.2.2

theorem q_zero : ∀ a : P, q a = 0 → a = 0 := by decide +kernel
theorem N_zero : ∀ v : T, N v = 0 → v = 0 := by decide +kernel

theorem Q_zero {u : U} (h : Q u = 0) : u = 0 :=
  Prod.ext (q_zero _ (congrArg Prod.fst h)) (q_zero _ (congrArg Prod.snd h))

@[simp] theorem q0 : q 0 = 0 := rfl
@[simp] theorem Q0 : Q 0 = 0 := rfl
@[simp] theorem N0 : N 0 = 0 := rfl
@[simp] theorem bil_zero (a : P) : bil a 0 = 0 := by simp [bil]
@[simp] theorem pol_zero (a : U) : pol a 0 = 0 := by simp [pol]

theorem q_line (a d : P) (t : K) :
    q (a + t • d) = q a + t * bil a d + t^2 * q d := by
  simp [q, bil]
  ring

theorem Q_line (a d : U) (t : K) :
    Q (a + t • d) = Q a + t • pol a d + t^2 • Q d :=
  Prod.ext (q_line _ _ _) (q_line _ _ _)

theorem q_curve (a b c : P) (t : K) :
    q (a + t • b + t^2 • c) = q a + t * bil a b + t^2 * (q b + bil a c) +
      t^3 * bil b c + t^4 * q c := by
  simp [q, bil]
  ring

def nlin (a d : T) : K :=
  3 * (a.1^2*d.1 + 2*a.2.1^2*d.2.1 + 4*a.2.2^2*d.2.2) -
    6 * (d.1*a.2.1*a.2.2 + a.1*d.2.1*a.2.2 + a.1*a.2.1*d.2.2)

theorem N_line (a d : T) (t : K) :
    N (a + t • d) = N a + t * nlin a d + t^2 * nlin d a + t^3 * N d := by
  simp [N, nlin]
  ring

def sumQ (a : B) := a.2.2.1 + Q a.1
def form (a : B) := q (sumQ a) + N a.2.1 + a.2.2.2
def slope (a d : B) := d.2.2.1 + pol a.1 d.1

def poly (a b c d e t : K) := a + t*b + t^2*c + t^3*d + t^4*e

theorem form_line (a d : B) (t : K) :
    form (a + t • d) = poly (form a)
      (bil (sumQ a) (slope a d) + nlin a.2.1 d.2.1 + d.2.2.2)
      (q (slope a d) + bil (sumQ a) (Q d.1) + nlin d.2.1 a.2.1)
      (bil (slope a d) (Q d.1) + N d.2.1) (q (Q d.1)) t := by
  have s : sumQ (a + t • d) = sumQ a + t • slope a d + t^2 • Q d.1 := by
    change a.2.2.1 + t • d.2.2.1 + Q (a.1 + t • d.1) = _
    rw [Q_line, ← add_assoc, add_add_add_comm]
    simp only [sumQ, slope, smul_add]
  simp only [form, s, q_curve, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    smul_eq_mul, N_line, poly]
  ring

private theorem fourth (a b c d e : K) :
    poly a b c d e 0 + 3 * poly a b c d e 1 - poly a b c d e 2 +
      3 * poly a b c d e 3 + poly a b c d e 4 = 3 * e := by
  unfold poly
  grind

/-- Fourth differences eliminate all the lower coefficients. -/
theorem levels {a d : B} {e : Row Bool}
    (h : ∀ i, form (a + slot i • d) = -3 * bit (e i)) :
    q (Q d.1) + delta e = 0 := by
  simp only [form_line] at h
  have step {b₀ b₁ b₂ b₃ b₄ : K}
      (g : ∀ i, poly b₀ b₁ b₂ b₃ b₄ (slot i) = -3 * bit (e i)) : b₄ + delta e = 0 := by
    have r := fourth b₀ b₁ b₂ b₃ b₄
    change poly b₀ b₁ b₂ b₃ b₄ (slot 0) + 3 * poly b₀ b₁ b₂ b₃ b₄ (slot 1) -
      poly b₀ b₁ b₂ b₃ b₄ (slot 2) + 3 * poly b₀ b₁ b₂ b₃ b₄ (slot 3) +
      poly b₀ b₁ b₂ b₃ b₄ (slot 4) = _ at r
    simp only [g] at r
    unfold delta
    grind
  exact step h

private theorem flat {a b c d e y : K} (h : ∀ i, poly a b c d e (slot i) = y) :
    b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  norm_num [slot, poly] at h₀ h₁ h₂ h₃ h₄
  grind

/-- Each individual level set has no nonconstant progression. -/
theorem rigid {a d : B} {y : K} (h : ∀ i, form (a + slot i • d) = y) : d = 0 := by
  simp only [form_line] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := flat h
  have hu := Q_zero (q_zero _ h₄)
  have hv := N_zero d.2.1 (by simpa [hu] using h₃)
  have hw := q_zero d.2.2.1 (by simpa [slope, hu, hv, nlin] using h₂)
  exact Prod.ext hu (Prod.ext hv (Prod.ext hw (by simpa [slope, hu, hv, hw, nlin] using h₁)))

theorem AP.rigid {t : Row B} (ht : AP t) {y : K} (h : ∀ i, form (t i) = y) :
    Same t := by
  obtain ⟨d, hd⟩ := ht
  have he : d = 0 := Five.rigid (a := t 0) (y := y) (fun i => by rw [← hd]; exact h i)
  intro i
  simpa [he] using hd i

end Shannon.Five
