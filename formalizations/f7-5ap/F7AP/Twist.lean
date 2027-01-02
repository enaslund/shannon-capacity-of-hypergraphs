module

public import F7AP.Radial

/-!
# The scalar twist and interpolation at four nonzero scalars

The eligible block at zero cancels the quadratic term inside q.
The cubic coefficient is then N(bᵥ). At a high level one of the two
plane components must vanish, allowing at most two high levels.
With levels −3 and −5 the interpolation rules out N(bᵥ) in {1, 4, 5}.
-/

@[expose] public section
namespace Shannon.Five

def J (w : P) : P := (-w.2, w.1)
def twist (r : K) (w : P) : P := w - r • J w
def untwist (r : K) (w : P) := (1 + r^2)⁻¹ • (w + r • J w)

theorem J_add (a b : P) : J (a+b) = J a + J b := by
  ext <;> simp [J, add_comm]

theorem J_smul (r : K) (a : P) : J (r • a) = r • J a := by
  ext <;> simp [J]

theorem J_inv (a : P) : J (-J a) = a := by simp [J]

theorem twist_inv : ∀ r : K, ∀ w : P, twist r (untwist r w) = w := by decide +kernel

/-- The second normalization multiplies F by four. In the cubic
coordinates this is multiplication by X² modulo X³ − 2. -/
def adjust (a : B) : B :=
  let v := a.2.1
  ((3 : K) • a.1, ((2 : K) • v.2.1, (2 : K) • v.2.2, v.1),
    (2 : K) • a.2.2.1, (4 : K) • a.2.2.2)

theorem form_adjust (a : B) : form (adjust a) = 4 * form a := by
  simp [form, sumQ, adjust, Q, q, N]
  grind

private theorem AP.undo {t : Row B} (h : AP (fun i => adjust (t i))) : AP t := by
  have v := h.snd.fst
  have ha := (h.fst.smul 5).pair
    ((v.snd.snd.pair ((v.fst.smul 4).pair (v.snd.fst.smul 4))).pair
      ((h.snd.snd.fst.smul 4).pair (h.snd.snd.snd.smul 2)))
  simpa only [adjust, ← mul_smul, show (5 : K) * 3 = 1 from rfl,
    show (4 : K) * 2 = 1 from rfl, show (2 : K) * 4 = 1 from rfl, one_smul] using ha

def adjustAt (r : K) (a : B) := if r^3 = 1 then a else adjust a

def level (r : K) : K := if r^3 = 1 then -3 else -5

def Allowed (r : K) (a : B) : Prop :=
  ∃ e : Bool, form a = level r * bit e ∧ (e → a.1.1 = 0 ∨ a.1.2 = 0)

theorem allowed (r : K) (a : B) (e : Bool)
    (he : form a = -3 * bit e ∧ (e → marked (Q a.1))) : Allowed r (adjustAt r a) := by
  have h (hi : e) := mark_axis (he.2 hi)
  by_cases hr : r^3 = 1
  · rw [adjustAt, ite_eq_left hr]
    exact ⟨e, by rw [level, ite_eq_left hr, he.1], h⟩
  rw [adjustAt, ite_eq_right hr]
  refine ⟨e, ?_, fun hi => ?_⟩
  · rw [form_adjust, he.1, ← mul_assoc, level, ite_eq_right hr]
    rfl
  · rcases h hi with hp|hp <;> simp [adjust, hp]

def normal (r : K) (a : B) : B := (a.1, a.2.1, twist r a.2.2.1, a.2.2.2)
def scale (z : NZ) (b : B) : B :=
  let a := adjustAt z.val⁻¹ b
  z.val • (a.1, a.2.1, untwist z.val⁻¹ a.2.2.1, a.2.2.2)

theorem recover (z : NZ) (a : B) :
    normal z.val⁻¹ (z.val⁻¹ • scale z a) = adjustAt z.val⁻¹ a := by
  simp only [scale, inv_smul_smul₀ z.property, normal, twist_inv]

theorem AP.rot {t : Row P} (h : AP t) : AP (fun i => J (t i)) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨J d, fun i => by simp only [hd i, J_add, J_smul]⟩

theorem AP.normal {t : Row B} (h : AP t) (r : K) : AP (fun i => Five.normal r (t i)) := by
  have hw := h.snd.snd.fst
  exact h.fst.pair (h.snd.fst.pair ((hw.sub (hw.rot.smul r)).pair h.snd.snd.snd))

theorem AP.unscale {t : Row B} {z : NZ} (h : AP (fun i => scale z (t i))) : AP t := by
  have ha := (h.smul z.val⁻¹).normal z.val⁻¹
  by_cases hz : (z.val⁻¹)^3 = 1
  · simpa only [recover, adjustAt, ite_eq_left hz] using ha
  · apply AP.undo
    simpa only [recover, adjustAt, ite_eq_right hz] using ha

def g (u : U) (w : P) := Q u - J w

def active (v : T) : Prop := N v = 1 ∨ N v = 4 ∨ N v = 5

instance (v : T) : Decidable (active v) := by unfold active; infer_instance

def Eligible (b : B) : Prop :=
  g b.1 b.2.2.1 = 0 ∧ b.1.1 ≠ 0 ∧ b.1.2 ≠ 0 ∧ active b.2.1

/-- Cancellation before the outer quadratic is applied. -/
theorem affine_sum {b : B} (hb : g b.1 b.2.2.1 = 0) (c : B) (r : K) :
    sumQ (normal r (c + r • b)) =
      sumQ c + r • (slope c b - J c.2.2.1) := by
  have h : Q b.1 = J b.2.2.1 := sub_eq_zero.mp hb
  change twist r (c.2.2.1 + r • b.2.2.1) + Q (c.1 + r • b.1) = _
  rw [Q_line, h, twist, J_add, J_smul, smul_add, sq, mul_smul]
  simp only [sumQ, slope, smul_sub, smul_add]
  abel

theorem cubic {b : B} (hb : Eligible b) (c : B) :
    ∃ a d e, ∀ r : K, form (normal r (c + r • b)) = poly a d e (N b.2.1) 0 r := by
  let w := slope c b - J c.2.2.1
  refine ⟨form c, bil (sumQ c) w + nlin c.2.1 b.2.1 + b.2.2.2,
    q w + nlin b.2.1 c.2.1, fun r => ?_⟩
  rw [form, affine_sum hb.1, q_line]
  change _ + N (c.2.1 + r • b.2.1) + (c.2.2.2 + r * b.2.2.2) = _
  rw [N_line]
  unfold w poly form
  ring

/-- Lagrange interpolation at the four reciprocals, with a common cube root of unity. -/
theorem interpolate (a b c d t : K) (h : t^3 = 1) :
    5 * poly a b c d 0 (t*6) + 5 * poly a b c d 0 (t*1) +
      6 * poly a b c d 0 (t*4) + 5 * poly a b c d 0 (t*5) = d := by
  unfold poly
  grind

private theorem one_root (a d : P) (hd : d ≠ 0) :
    ∃ z : K, ∀ t : K, a + t • d = 0 → t = z := by
  by_cases h : ∃ t : K, a + t • d = 0
  · obtain ⟨z, hz⟩ := h
    refine ⟨z, fun t ht => sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_right hd)⟩
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel (ht.trans hz.symm)
  · exact ⟨0, fun t ht => (h ⟨t, ht⟩).elim⟩

private theorem two_flags :
    ∀ x y : K, ∀ a b c d : Bool,
      (a → 6 = x ∨ 6 = y) → (b → 1 = x ∨ 1 = y) →
      (c → 4 = x ∨ 4 = y) → (d → 5 = x ∨ 5 = y) →
      let s := 5 * (level 6 * bit a) + 5 * (level 1 * bit b) +
        6 * (level 4 * bit c) + 5 * (level 5 * bit d)
      ¬(s = 1 ∨ s = 4 ∨ s = 5) := by decide +kernel

def special (i : K) : Prop := i = 6 ∨ i = 1 ∨ i = 4 ∨ i = 5

instance (i : K) : Decidable (special i) := by unfold special; infer_instance

theorem no_four {b : B} (hb : Eligible b) (c : B) (t : K) (ht : t^3 = 1)
    (h : ∀ i : K, special i → Allowed (t*i) (normal (t*i) (c + (t*i) • b))) : False := by
  have ht' : t ≠ 0 := by intro h; simp [h] at ht
  obtain ⟨x, hx⟩ := one_root c.1.1 (t • b.1.1) (smul_ne_zero ht' hb.2.1)
  obtain ⟨y, hy⟩ := one_root c.1.2 (t • b.1.2) (smul_ne_zero ht' hb.2.2.1)
  obtain ⟨a, d, e, he⟩ := cubic hb c
  have at_i (i : K) (hi : special i) :
      ∃ f : Bool, poly a d e (N b.2.1) 0 (t*i) = level i * bit f ∧ (f → i = x ∨ i = y) := by
    obtain ⟨f, hf, hm⟩ := h i hi
    have lev : level (t*i) = level i := by simp [level, mul_pow, ht]
    rw [lev] at hf
    refine ⟨f, (he _).symm.trans hf, fun hl => ?_⟩
    rcases hm hl with ha|ha
    · exact Or.inl (hx i (by rw [← mul_smul, mul_comm]; exact ha))
    · exact Or.inr (hy i (by rw [← mul_smul, mul_comm]; exact ha))
  obtain ⟨l, hl, pl⟩ := at_i 6 (by decide)
  obtain ⟨m, hm, pm⟩ := at_i 1 (by decide)
  obtain ⟨n, hn, pn⟩ := at_i 4 (by decide)
  obtain ⟨r, hr, pr⟩ := at_i 5 (by decide)
  have eq := interpolate a d e (N b.2.1) t ht
  rw [hl, hm, hn, hr] at eq
  have bad := two_flags x y l m n r pl pm pn pr
  dsimp only at bad
  rw [eq] at bad
  exact bad hb.2.2.2

end Shannon.Five
