module

public import F7AP.Twist

/-!
# Ten addresses for the scalar-zero part

Row `01679FGHST` of `quadratic.txt`, indexed by a + 7b, has strict
cost on every nonconstant quadratic reading. The next two entries of
such a reading are determined by the first three.
-/

@[expose] public section
namespace Shannon.Five
namespace Address

def price (p : P) : Score :=
  match p.1.val + 7*p.2.val with
  | 0 => (2, 10)
  | 1 => (0, 9)
  | 6 => (1, 9)
  | 7 | 9 => (9, 5)
  | 15 | 17 => (14, 2)
  | 16 => (15, 2)
  | 28 | 29 => (9, 0)
  | _ => (0, 0)

abbrev Addr := {p : P // price p ≠ (0, 0)}

theorem count : Fintype.card Addr = 10 := by decide +kernel

def next (a b c : P) := a - (3 : K) • b + (3 : K) • c

private theorem checked :
    ∀ a b c : Addr, let d := next a.val b.val c.val
    let e := next b.val c.val d
    price d ≠ (0, 0) → price e ≠ (0, 0) →
    Scored ![price a, price b, price c, price d, price e] (a.val = b.val ∧ a.val = c.val) := by
  decide +kernel

def curve (a b c : P) (i : Fin 5) := a + slot i • b + slot i ^ 2 • c

private theorem three (a b c : P) :
    next (curve a b c 0) (curve a b c 1) (curve a b c 2) = curve a b c 3 := by
  ext <;> norm_num [next, curve, slot] <;> grind

private theorem four (a b c : P) :
    next (curve a b c 1) (curve a b c 2) (curve a b c 3) = curve a b c 4 := by
  ext <;> norm_num [next, curve, slot] <;> grind

private theorem flat (a b c : P)
    (h : curve a b c 0 = curve a b c 1 ∧ curve a b c 0 = curve a b c 2) :
    b = 0 ∧ c = 0 := by
  simp only [Prod.ext_iff] at h ⊢
  norm_num [curve, slot] at h ⊢
  grind

theorem curve_score (a b c : P) (h : ∀ i, price (curve a b c i) ≠ (0, 0)) :
    Scored (fun i => price (curve a b c i)) (b = 0 ∧ c = 0) := by
  have t := checked ⟨_, h 0⟩ ⟨_, h 1⟩ ⟨_, h 2⟩
  dsimp only at t
  rw [three, four] at t
  have e : ![price (curve a b c 0), price (curve a b c 1), price (curve a b c 2),
      price (curve a b c 3), price (curve a b c 4)] = fun i => price (curve a b c i) := by
    funext i
    fin_cases i <;> rfl
  rw [e] at t
  exact (t (h 3) (h 4)).imp (flat a b c)

theorem expand (u d : U) (w v : P) (i : Fin 5) :
    g (u + slot i • d) (w + slot i • v) = curve (g u w) (pol u d - J v) (Q d) i := by
  unfold g curve
  rw [Q_line, J_add, J_smul, smul_sub]
  abel

/-- The quadratic parts of the two addresses agree after fixing the u difference. -/
theorem difference {u a : Row U} {w b : Row P} (hu : AP u) (hw : AP w) (hb : AP b)
    (ha : Same (fun i => a i - u i)) : AP (fun i => g (u i) (w i) - g (a i) (b i)) := by
  obtain ⟨d, hd⟩ := hu
  obtain ⟨v, hv⟩ := hw
  obtain ⟨r, hr⟩ := hb
  have he (i) : a i = a 0 + slot i • d := by
    have hi : a i - u i = a 0 - u 0 := ha i
    rw [sub_eq_iff_eq_add.mp hi, hd i]
    abel
  refine ⟨(pol (u 0) d - J v) - (pol (a 0) d - J r), fun i => ?_⟩
  dsimp only
  rw [hd i, hv i, he i, hr i, expand, expand, smul_sub]
  unfold curve
  abel

/-- Constant address also forces zero step in the four u coordinates. -/
theorem scored {u : Row U} {w : Row P} (hu : AP u) (hw : AP w)
    (h : ∀ i, price (g (u i) (w i)) ≠ (0, 0)) :
    Scored (fun i => price (g (u i) (w i))) (Same u ∧ Same (fun i => g (u i) (w i))) := by
  obtain ⟨d, hd⟩ := hu
  obtain ⟨v, hv⟩ := hw
  have eq : (fun i => g (u i) (w i)) = curve (g (u 0) (w 0)) (pol (u 0) d - J v) (Q d) := by
    funext i
    rw [hd i, hv i, expand]
  have t := curve_score (g (u 0) (w 0)) (pol (u 0) d - J v) (Q d) (by rw [← eq]; exact h)
  rw [← eq] at t
  refine t.imp (fun ⟨hl, hq⟩ => ⟨fun i => by simpa [Q_zero hq] using hd i, ?_⟩)
  rw [eq]
  intro i
  simp [curve, hl, hq]

end Address
end Shannon.Five
